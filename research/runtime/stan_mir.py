"""Fail-closed importer for a bounded subset of stanc3 v2.40.0 lowered MIR.

Input is trusted compiler output from `stanc --O0 --debug-mir model.stan`,
not a Stan source parser or a validator for hostile, hand-authored MIR.
Returns the unconstrained log target with Jacobian adjustments. Full,
proportional and prepared-full target modes follow the supported Stan 2.40
finite-domain density semantics; legacy retains the old arbitrary offset.
Generated quantities are ignored.
Unsupported operations, types, declarations and control flow are rejected.
"""
from dataclasses import dataclass
from fractions import Fraction
import re
import math

from axiomad_v2 import InvalidProgram, fraction
from stan_subset import WireBuilder, lit, par
from structured_reference import prepare_ideal

MAX_DIM = 100_000
MAX_TERMS = 200_000
TOKEN = re.compile(r'\s*(\(|\)|"(?:[^"\\]|\\.)*"|[^\s()"]+)')


def require(ok, message):
    if not ok:
        raise InvalidProgram(f"MIR: {message}")


def sexp(text):
    require(isinstance(text, str) and len(text) <= 8 * 1024**2, "input size")
    text = text.rstrip()
    stack = [[]]
    pos = count = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        require(m is not None, "invalid S-expression")
        t = m[1]; pos = m.end(); count += 1
        require(count <= 500_000, "token limit")
        if t == "(":
            require(len(stack) < 128, "nesting limit")
            stack.append([])
        elif t == ")":
            require(len(stack) > 1, "unexpected close")
            x = stack.pop(); stack[-1].append(x)
        else:
            stack[-1].append(t)
    require(len(stack) == 1 and len(stack[0]) == 1, "incomplete S-expression")
    return stack[0][0]


def record(xs):
    require(isinstance(xs, list), "expected record")
    out = {}
    for x in xs:
        require(isinstance(x, list) and len(x) == 2 and isinstance(x[0], str), "record field")
        require(x[0] not in out, "duplicate record field")
        out[x[0]] = x[1]
    return out


def tagged(x, tag, n=None):
    return isinstance(x, list) and bool(x) and x[0] == tag and (n is None or len(x) == n)


def pattern(x):
    r = record(x)
    require(set(r) == {"pattern", "meta"} and isinstance(r["pattern"], list) and r["pattern"], "pattern wrapper")
    return r["pattern"]


def expr_type(x):
    return record(record(x)["meta"])["type_"]


def number(x):
    require(isinstance(x, str) and len(x) <= 100 and re.fullmatch(r'[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d{1,3})?', x), "number literal")
    q = Fraction(x)
    require(abs(q) <= 10**100 and q.denominator <= 10**100, "number range")
    return q


@dataclass(frozen=True)
class Shape:
    kind: str
    dims: tuple = ()

    @property
    def size(self):
        return self.dims[0] if self.dims else 1

    @property
    def type(self):
        return {"int":"UInt", "real":"UReal", "vec":"UVector", "row":"URowVector", "array":["UArray","UReal"], "matrix":"UMatrix"}[self.kind]


REAL = Shape("real")
INT = Shape("int")


@dataclass(frozen=True)
class MIRLowered:
    model: str
    text: str
    data: tuple
    param_names: tuple  # Stan parameter order, unconstrained coordinates
    target_mode: str = "full"

    def prepare(self):
        """Independent diagnostic interpreter (bounded, not the native plan)."""
        return prepare_ideal(self.text, self.data)


@dataclass(frozen=True)
class Value:
    shape: Shape
    reg: int | None = None
    matrix: tuple | None = None


class Compiler:
    def __init__(self, tree, data, target_mode="full"):
        require(target_mode in ("full", "proportional", "prepared-full", "legacy"), "unknown target mode")
        self.target_mode = target_mode
        self.constants = {}  # prepared-full only; register -> finite binary64 values
        self.const_registers = {}
        self.prog = record(tree)
        require(set(self.prog) == {"functions_block", "input_vars", "prepare_data", "log_prob", "reverse_mode_log_prob", "generate_quantities", "transform_inits", "unconstrain_array", "output_vars", "prog_name", "prog_path"}, "unsupported program fields")
        require(all(self.prog[x] == [] for x in ("functions_block", "reverse_mode_log_prob", "transform_inits", "unconstrain_array")), "requires unoptimized lowered MIR without user functions")
        self.data = dict(data)
        self.shapes = {}; self.fixed = {}; self.params = {}; self.outputs = {}; self.names = []
        self.values = {}; self.declared = {}; self.immutable = set(); self.seen_decls = set()
        self.loop_env = {}; self.loop_steps = 0
        for entry in self.prog["input_vars"]:
            require(isinstance(entry, list) and len(entry) == 3 and isinstance(entry[0], str), "input declaration")
            name, _, st = entry
            require(name not in self.shapes and name in data, f"missing or duplicate data {name}")
            shape = self.shape(st); self.shapes[name] = shape
            self.fixed[name] = self.validate_data(shape, data[name])
        for entry in self.prog["output_vars"]:
            require(isinstance(entry, list) and len(entry) == 3 and isinstance(entry[0], str), "output declaration")
            name, _, fields = entry; f = record(fields)
            require(set(f) == {"out_unconstrained_st", "out_constrained_st", "out_block", "out_trans"}, "output fields")
            require(name not in self.shapes and name not in self.outputs, "duplicate output")
            s = self.shape(f["out_constrained_st"])
            require(s == self.shape(f["out_unconstrained_st"]) and s.kind not in {"int","matrix"}, "unsupported parameter/output shape")
            require(f["out_block"] in ("Parameters", "TransformedParameters"), "unsupported output block")
            t = f["out_trans"]
            if f["out_block"] == "Parameters":
                require(t == "Identity" or tagged(t,"Lower",2) or tagged(t,"Upper",2) or tagged(t,"LowerUpper",3), "unsupported parameter constraint")
                bounds = () if t == "Identity" else tuple(self.fixed_scalar(e) for e in t[1:])
                if len(bounds) == 2: require(bounds[0] < bounds[1], "invalid parameter interval")
                self.params[name] = (s, t if t == "Identity" else t[0], bounds)
                self.names.extend([name] if s.kind == "real" else [f"{name}[{i+1}]" for i in range(s.size)])
            else:
                require(t == "Identity", "constrained transformed parameter")
            self.outputs[name] = s
        require(len(self.names) <= MAX_DIM, "parameter limit")
        require(sum(math.prod(s.dims) for s in self.shapes.values()) <= MAX_TERMS, "fixed data limit")
        self.b = WireBuilder(len(self.names)); self.work = 0
        self.target = self.scalar(0)
        self.prepare_data()
        for name, s in self.shapes.items():
            x = self.fixed[name]
            if s.kind == "matrix":
                self.values[name] = Value(s, matrix=tuple(tuple(self.b.fixed(y) for y in row) for row in x))
            else:
                self.values[name] = self.constant(s, x)
            self.immutable.add(name)
        off = 0
        for name, (s, transform, bounds) in self.params.items():
            raw = Value(s, self.b.vec([par(i) for i in range(off, off+s.size)])); off += s.size
            if transform in ("Lower", "Upper"):
                self.add_target(self.reduce(raw)); raw = self.unary(raw,"exp")
                if transform == "Upper": raw = self.unary(raw,"neg")
                raw = self.binary("add", raw, self.scalar(bounds[0]))
            elif transform == "LowerUpper":
                lo, hi = bounds; span = self.scalar(hi-lo)
                jac = self.binary("add", self.unary(span,"log"),
                    self.unary(self.binary("add",self.unary(raw,"softplus"),
                        self.unary(self.unary(raw,"neg"),"softplus")),"neg"))
                self.add_target(self.reduce(jac))
                raw = self.binary("add", self.scalar(lo), self.binary("mul",span,self.unary(raw,"sigmoid")))
            self.values[name] = raw; self.immutable.add(name)

    def fixed_scalar(self, e):
        p = pattern(e)
        if tagged(p,"Lit",3) and p[1] in ("Int","Real"):
            return number(p[2])
        if tagged(p,"Var",2) and p[1] in self.loop_env:
            return Fraction(self.loop_env[p[1]])
        if tagged(p,"FunApp",3) and expr_type(e) == "UInt" and tagged(p[1],"StanLib",4) and p[1][2:] == ["FnPlain","AoS"]:
            name = p[1][1]; args = list(map(self.fixed_scalar,p[2]))
            require(all(x.denominator == 1 for x in args),"noninteger fixed index")
            if name in ("Plus__","Minus__","Times__") and len(args)==2:
                a,b=args; r=a+b if name=="Plus__" else a-b if name=="Minus__" else a*b
            elif name=="PMinus__" and len(args)==1: r=-args[0]
            else: raise InvalidProgram("MIR: unsupported fixed integer expression")
            require(-2**31 <= r < 2**31,"integer arithmetic overflow")
            return r
        if tagged(p,"Var",2) and p[1] in self.fixed and self.shapes[p[1]].kind in ("real","int"):
            return self.fixed[p[1]][0]
        if tagged(p,"Promotion",4) and p[2] == "UReal":
            return self.fixed_scalar(p[1])
        raise InvalidProgram("MIR: unsupported fixed scalar expression")

    def dim(self, e, allow_zero=False):
        require(expr_type(e) == "UInt", "noninteger dimension")
        q = self.fixed_scalar(e)
        require(q.denominator == 1 and (0 if allow_zero else 1) <= q <= MAX_DIM, "unsupported dimension (zero-sized model variables are not supported)")
        return int(q)

    def shape(self, st):
        if st == "SInt": return INT
        if st == "SReal": return REAL
        if tagged(st,"SArray",3) and st[1] == "SReal": return Shape("array", (self.dim(st[2]),))
        if isinstance(st,list) and len(st)==3 and st[0] in ("SVector","SRowVector") and st[1] == "AoS":
            return Shape("vec" if st[0]=="SVector" else "row", (self.dim(st[2]),))
        if tagged(st,"SMatrix",4) and st[1] == "AoS":
            m,n = self.dim(st[2]),self.dim(st[3]); require(m*n<=MAX_TERMS,"matrix term limit")
            return Shape("matrix", (m,n))
        raise InvalidProgram(f"MIR: unsupported sized type {str(st)[:100]}")

    def validate_data(self,s,x):
        def real(v):
            require(type(v) in (int,float,Fraction), "numeric data")
            q = fraction(v)
            require(math.isfinite(float(q)), "nonfinite real data")
            return q
        def vector(v,n):
            require(isinstance(v,(tuple,list)) and len(v)==n,"data vector shape")
            return tuple(map(real,v))
        if s.kind == "int":
            require(type(x) is int and -2**31 <= x < 2**31, "Stan integer data")
            return (Fraction(x),)
        if s.kind == "real": return (real(x),)
        if s.kind == "matrix":
            require(isinstance(x,(list,tuple)) and len(x)==s.dims[0], "data matrix shape")
            return tuple(vector(row,s.dims[1]) for row in x)
        return vector(x,s.size)

    def decl(self,p):
        require(tagged(p,"Decl",5),"declaration")
        f=record(p[1:]); require(set(f)=={"decl_adtype","decl_id","decl_type","initialize"},"declaration fields")
        require(f["initialize"] == "Default" and tagged(f["decl_type"],"Sized",2),"unsupported declaration initialization")
        return f["decl_id"], self.shape(f["decl_type"][1])

    def prepare_data(self):
        seen=set()
        for st in self.prog["prepare_data"]:
            p=pattern(st)
            if tagged(p,"Decl",5):
                name,s=self.decl(p); require(name in self.shapes and self.shapes[name]==s and name not in seen,"transformed data/duplicate declaration")
                seen.add(name); continue
            require(tagged(p,"NRFunApp",3) and tagged(p[1],"CompilerInternal",2),"unsupported prepare_data statement")
            f,args=p[1][1],p[2]
            if f=="FnValidateSize":
                require(isinstance(args,list) and len(args)==3 and all(tagged(pattern(e),"Lit",3) and pattern(e)[1]=="Str" for e in args[:2]), "size check")
                self.dim(args[2],allow_zero=True); continue
            require(tagged(f,"FnCheck",4),"unsupported data check")
            fs=record(f[1:]); require(set(fs)=={"trans","var_name","var"},"data check fields")
            name=fs["var_name"]; require(name in seen and pattern(fs["var"])==["Var",name],"data check variable")
            trans=fs["trans"]
            require(isinstance(trans,list) and trans[0] in ("Lower","Upper","LowerUpper") and args==trans[1:],"unsupported data constraint")
            vals=self.fixed[name]; vals=tuple(v for row in vals for v in row) if self.shapes[name].kind=="matrix" else vals
            bounds=list(map(self.fixed_scalar,args))
            require((trans[0]=="Lower" and len(bounds)==1 and all(v>=bounds[0] for v in vals)) or (trans[0]=="Upper" and len(bounds)==1 and all(v<=bounds[0] for v in vals)) or (trans[0]=="LowerUpper" and len(bounds)==2 and bounds[0]<=bounds[1] and all(bounds[0]<=v<=bounds[1] for v in vals)),"data constraint failed")
        require(seen==set(self.shapes),"missing data declaration")

    def constant(self, shape, values):
        if self.target_mode != "prepared-full":
            return Value(shape,self.b.vec([self.b.fixed(y) for y in values]))
        values=tuple(map(float,values))
        require(all(math.isfinite(v) for v in values),"nonfinite prepared constant")
        # Reuse constants without identifying +0.0 with -0.0.
        key=(shape,tuple(v.hex() for v in values))
        if key in self.const_registers: return self.const_registers[key]
        v=Value(shape,self.b.vec([self.b.fixed(y) for y in values]))
        self.constants[v.reg]=values; self.const_registers[key]=v
        return v
    def scalar(self,x): return self.constant(REAL,(x,))
    def unary(self,x,op):
        require(x.reg is not None and x.shape.kind!="int","unary real operand")
        if x.reg in self.constants:
            def apply(v):
                if op=="neg": return -v
                if op=="square": return v*v
                if op=="exp": return math.exp(v)
                if op=="log":
                    require(v>0,"log requires positive argument"); return math.log(v)
                if op=="inv":
                    require(v!=0,"reciprocal of zero"); return 1/v
                if op=="softplus": return max(v,0.)+math.log1p(math.exp(-abs(v)))
                if op=="sigmoid":
                    e=math.exp(-abs(v)); return (1. if v>=0 else e)/(1.+e)
                raise InvalidProgram("MIR: unknown unary operation")
            return self.constant(x.shape,tuple(apply(v) for v in self.constants[x.reg]))
        return Value(x.shape,self.b.unary(x.reg,op))
    def reduce(self,x):
        require(x.reg is not None and x.shape.kind!="int","real reduction")
        if x.reg in self.constants:
            # Match the native left-to-right accumulation, not Python's compensated sum.
            v=0.
            for a in self.constants[x.reg]: v+=a
            return self.scalar(v)
        return Value(REAL,self.b.sum(x.reg))
    def broadcast(self,x,s):
        if x.shape==s: return x
        require(x.shape==REAL and s.kind not in ("int","matrix"),"broadcast shape")
        self.work+=s.size; require(self.work<=MAX_TERMS,"broadcast work limit")
        if x.reg in self.constants: return self.constant(s,self.constants[x.reg]*s.size)
        return Value(s,self.b.emit(f"broadcast {self.b.ref(x.reg)} {s.size}",s.size))
    def binary(self,op,a,b):
        require(a.reg is not None and b.reg is not None and a.shape.kind!="int" and b.shape.kind!="int","binary real operands")
        s=b.shape if a.shape==REAL else a.shape
        a,b=self.broadcast(a,s),self.broadcast(b,s)
        if a.reg in self.constants and b.reg in self.constants:
            fn={"add":lambda x,y:x+y,"mul":lambda x,y:x*y}[op]
            return self.constant(s,tuple(fn(x,y) for x,y in zip(self.constants[a.reg],self.constants[b.reg],strict=True)))
        if op=="add": r=self.b.add(a.reg,b.reg)
        elif op=="mul": r=self.b.emit(f"mul {self.b.ref(a.reg)} {self.b.ref(b.reg)}",s.size)
        else: raise InvalidProgram("MIR: unknown binary operation")
        return Value(s,r)
    def add_target(self,x):
        require(x.shape==REAL,"nonscalar target")
        self.target=self.binary("add",self.target,x)
    def density(self,name,args,*,propto=False,active=(True,True,True)):
        require(len(args)==3 and all(a.reg is not None and a.shape.kind!="int" for a in args),"density arguments")
        lengths={a.shape.size for a in args if a.shape!=REAL}; require(len(lengths)<=1,"density size mismatch")
        s=Shape("vec",(next(iter(lengths)),)) if lengths else REAL
        # Domain checks are intentionally retained in proportional mode for the
        # finite positive-scale subset. Stan's nonfinite/-inf behavior is outside it.
        y,mu,sigma=(self.broadcast(a,s) if a.shape==REAL else Value(s,a.reg) for a in args)
        legacy=self.target_mode=="legacy"
        # In prepared-full mode, compute the scalar log/reciprocal before
        # broadcasting; one expensive operation rather than N. Multiplying
        # the log sum by its multiplicity is an exact-real rewrite, not a
        # promise of bitwise equality to full mode.
        original_scale=args[2]
        if self.target_mode=="prepared-full" and original_scale.shape==REAL and s!=REAL:
            logscale=self.binary("mul",self.unary(original_scale,"log"),self.scalar(s.size))
            invscale=self.broadcast(self.unary(original_scale,"inv"),s)
        else:
            logscale=self.reduce(self.unary(sigma,"log"))
            invscale=self.unary(sigma,"inv")
        logy=self.unary(y,"log") if name=="lognormal_lpdf" else None
        if propto and not any(active): return self.scalar(0)
        resid_y=logy if logy is not None else y
        z=self.binary("mul",self.binary("add",resid_y,self.unary(mu,"neg")),invscale)
        if name == "logistic_lpdf":
            term = self.unary(self.reduce(self.binary("add",self.unary(z,"softplus"),self.unary(self.unary(z,"neg"),"softplus"))),"neg")
        elif name in ("normal_lpdf","lognormal_lpdf"):
            term=self.binary("mul",self.reduce(self.unary(z,"square")),self.scalar(Fraction(-1,2)))
        elif name=="cauchy_lpdf": term=self.unary(self.reduce(self.unary(self.binary("add",self.unary(z,"square"),self.scalar(1)),"log")),"neg")
        else: raise InvalidProgram("MIR: density unsupported")
        if not propto or active[2]: term=self.binary("add",term,self.unary(logscale,"neg"))
        if logy is not None and (not propto or active[0]):
            term=self.binary("add",term,self.unary(self.reduce(logy),"neg"))
        # Stan 2.40.0 lognormal_lpdf includes NEG_LOG_SQRT_TWO_PI even
        # in proportional mode, unlike normal_lpdf. Do not silently normalize it away.
        if not legacy and (not propto or name=="lognormal_lpdf"):
            c=(-0.5*math.log(2*math.pi) if name in ("normal_lpdf","lognormal_lpdf") else
               -math.log(math.pi) if name=="cauchy_lpdf" else 0.)
            if c: term=self.binary("add",term,self.scalar(c*s.size))
        return term

    def expression(self,e,allow_density=False):
        p=pattern(e); t=expr_type(e)
        if tagged(p,"Var",2):
            if p[1] in self.loop_env: x=Value(INT,self.scalar(self.loop_env[p[1]]).reg)
            else:
                require(p[1] in self.values,"uninitialized/unknown variable"); x=self.values[p[1]]
        elif tagged(p,"Indexed",3):
            a=self.expression(p[1]); indices=p[2]
            require(a.shape.kind in ("vec","row","array") and len(indices)==1 and tagged(indices[0],"Single",2),"unsupported indexing")
            ie=indices[0][1]; require(expr_type(ie)=="UInt","noninteger index")
            q=self.fixed_scalar(ie); require(q.denominator==1 and 1<=q<=a.shape.size,"index out of range")
            x=Value(REAL,self.b.emit(f"gather {self.b.ref(a.reg)} {int(q)-1}",1))
        elif tagged(p,"Lit",3) and p[1] in ("Int","Real"):
            x=self.scalar(number(p[2])); x=Value(INT,x.reg) if p[1]=="Int" else x
        elif tagged(p,"Promotion",4) and p[2]=="UReal":
            a=self.expression(p[1]); require(a.shape in (INT,REAL),"unsupported promotion"); x=Value(REAL,a.reg)
        elif tagged(p,"FunApp",3):
            f=p[1]; require(tagged(f,"StanLib",4) and f[3]=="AoS","unsupported function dispatch")
            name=f[1]; mode=f[2]; args=[self.expression(a) for a in p[2]]
            if name in ("normal_lpdf","cauchy_lpdf","lognormal_lpdf","logistic_lpdf"):
                require(allow_density and mode in (["FnLpdf","true"],["FnLpdf","false"]),"density must be a direct target contribution")
                levels=[record(record(a)["meta"])["adlevel"] for a in p[2]]
                require(all(a in ("DataOnly","AutoDiffable") for a in levels),"unsupported density AD level")
                x=self.density(name,args,propto=self.target_mode=="proportional" and mode[1]=="true",active=tuple(a=="AutoDiffable" for a in levels))
            else:
                require(mode=="FnPlain","unsupported function mode")
                u={"exp":"exp","log":"log","square":"square","inv":"inv","PMinus__":"neg","log1p_exp":"softplus","inv_logit":"sigmoid"}
                if name in u and len(args)==1: x=self.unary(args[0],u[name])
                elif name=="PPlus__" and len(args)==1: x=args[0]
                elif name=="sum" and len(args)==1: x=self.reduce(args[0])
                elif name=="dot_product" and len(args)==2:
                    require(args[0].shape.kind in ("vec","row","array") and args[1].shape.kind in ("vec","row","array") and args[0].shape.size==args[1].shape.size,"dot shape")
                    x=self.reduce(self.binary("mul",args[0],Value(args[0].shape,args[1].reg)))
                elif name=="Times__" and len(args)==2 and args[0].shape.kind=="matrix":
                    a,b=args; m,n=a.shape.dims; require(a.matrix is not None and b.shape==Shape("vec",(n,)),"matrix-vector shape")
                    self.work+=m*n; require(self.work<=MAX_TERMS,"matrix work limit")
                    x=Value(Shape("vec",(m,)),self.b.mat(b.reg,a.matrix))
                elif name in ("Plus__","Minus__","Times__","EltTimes__","Divide__","EltDivide__") and len(args)==2:
                    a,b=args
                    if name=="Times__": require(REAL in (a.shape,b.shape),"unsupported matrix product")
                    if name=="Divide__": require(b.shape==REAL,"unsupported division")
                    if name=="Minus__": b=self.unary(b,"neg")
                    if name in ("Divide__","EltDivide__"): b=self.unary(b,"inv")
                    x=self.binary("add" if name in ("Plus__","Minus__") else "mul",a,b)
                else: raise InvalidProgram(f"MIR: unsupported function {name}")
        else: raise InvalidProgram(f"MIR: unsupported expression {p[0]}")
        require(x.shape.type==t,"expression type mismatch")
        return x

    def statements(self,stmts,depth=0):
        require(depth<64,"statement depth")
        for st in stmts:
            p=pattern(st)
            if tagged(p,"Decl",5):
                name,s=self.decl(p); require(name not in self.seen_decls and name not in self.shapes,"shadowing/duplicate declaration")
                self.seen_decls.add(name)
                if name in self.params: require(depth==0 and s==self.params[name][0],"parameter declaration mismatch")
                else:
                    require(name not in self.values and s.kind not in ("int","matrix"),"unsupported local declaration")
                    self.declared[name]=s
            elif tagged(p,"Assignment",4):
                lhs,t,e=p[1:]; require(isinstance(lhs,list) and len(lhs)==2 and lhs[1]==[] and tagged(lhs[0],"LVariable",2),"indexed assignment unsupported")
                name=lhs[0][1]; require(name in self.declared and name not in self.immutable,"assignment to undeclared/immutable value")
                x=self.expression(e); require(x.shape==self.declared[name] and t==x.shape.type,"assignment type")
                self.values[name]=x
            elif tagged(p,"TargetPE",2): self.add_target(self.expression(p[1],allow_density=True))
            elif tagged(p,"For",5):
                f=record(p[1:]); require(set(f)=={"loopvar","lower","upper","body"},"loop fields")
                name=f["loopvar"]; require(isinstance(name,str) and name not in self.values and name not in self.declared and name not in self.loop_env and name not in self.seen_decls,"loop shadowing")
                require(expr_type(f["lower"])==expr_type(f["upper"])=="UInt","loop bound type")
                lo,hi=(self.fixed_scalar(f[k]) for k in ("lower","upper"))
                require(lo.denominator==hi.denominator==1 and -2**31<=lo<2**31 and -2**31<=hi<2**31-1,"loop bound range")
                count=max(0,int(hi-lo+1)); require(count<=MAX_DIM-self.loop_steps,"loop expansion limit")
                for i in range(int(lo),int(hi)+1):
                    self.loop_steps+=1; require(self.loop_steps<=MAX_DIM,"loop expansion limit")
                    self.loop_env[name]=i; seen=set(self.seen_decls); before=set(self.declared)
                    self.statements([f["body"]],depth+1)
                    for local in set(self.declared)-before:
                        self.declared.pop(local); self.values.pop(local,None)
                    self.seen_decls=seen
                    del self.loop_env[name]
            elif tagged(p,"Block",2):
                before=set(self.declared); self.statements(p[1],depth+1)
                for name in set(self.declared)-before:
                    self.declared.pop(name); self.values.pop(name,None)
            else: raise InvalidProgram(f"MIR: unsupported statement {p[0]}")
            require(len(self.b.lines)<=50_000 and len(self.b.data)<=MAX_TERMS,"program size")

    def compile(self):
        self.statements(self.prog["log_prob"])
        require(set(self.params)<=self.seen_decls,"missing parameter declarations")
        for name,s in self.outputs.items():
            require(name in self.values and self.values[name].shape==s,"missing output declaration or assignment")
        text,data=self.b.finish(self.target.reg)
        text=text.replace("AXIOMAD 2\n","AXIOMAD 3\n",1)
        require(len(text)<=16*1024**2,"wire size")
        return MIRLowered(str(self.prog["prog_name"]),text,data,tuple(self.names),self.target_mode)


def lower_mir(text, data, *, target_mode="full"):
    """Lower trusted stanc3 v2.40.0 `--O0 --debug-mir` output or reject it."""
    try:
        return Compiler(sexp(text),data,target_mode).compile()
    except (KeyError, TypeError, IndexError, OverflowError, RecursionError, ZeroDivisionError) as e:
        raise InvalidProgram(f"MIR: invalid or unsupported structure ({type(e).__name__})") from e


def main():
    import argparse
    import json
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mir", type=Path)
    parser.add_argument("data", type=Path, help="Stan data JSON")
    parser.add_argument("output", type=Path, help="portable V3 .axd file")
    parser.add_argument("--target-mode", choices=("full","proportional","prepared-full","legacy"), default="full")
    args = parser.parse_args()
    model = lower_mir(args.mir.read_text(encoding="utf-8"), json.loads(args.data.read_text(encoding="utf-8")), target_mode=args.target_mode)
    args.output.write_text(model.text, encoding="ascii")
    meta = {"model":model.model, "data":list(map(float,model.data)), "param_names":model.param_names,
            "input":[1.0], "input_direction":[0.0], "jacobian":True, "target_mode":model.target_mode, "normalized":model.target_mode in ("full","prepared-full")}
    args.output.with_suffix(".json").write_text(json.dumps(meta,indent=2)+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
