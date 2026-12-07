"""Independent, bounded exact/interval interpretation of V2 and V3 wire programs.

This expands small operator actions into the existing scalar oracle. It is not
the native parser or a proof of binary64 arithmetic. Use only for trusted,
small diagnostic programs; exact rational arithmetic can be expensive.
"""
from axiomad_v2 import Builder, InvalidProgram, LIMIT, Plan, UNARY, nat

REFERENCE_TERMS = 200_000
REFERENCE_NODES = 200_000


def prepare_ideal(text, data):
    if len(text) > 16 * 1024**2 or not text.isascii():
        raise InvalidProgram("reference text limit or encoding")
    lines = [line for line in text.split("\n") if line]
    if not 3 <= len(lines) <= 100_002 or lines[0] not in {"AXIOMAD 2", "AXIOMAD 3"}:
        raise InvalidProgram("reference header")
    v3 = lines[0] == "AXIOMAD 3"
    header = lines[1].split(" ")
    if len(header) < 3 or header[0] != "inputs":
        raise InvalidProgram("reference input header")
    d, p = map(nat, header[1:3])
    shapes = tuple(map(nat, header[3:]))
    if d != len(data) or sum(shapes) + p + d > REFERENCE_NODES:
        raise InvalidProgram("reference input limit")
    b = Builder()
    params = tuple(b.emit("param", i) for i in range(p))
    inputs = tuple(b.emit("input", i) for i in range(sum(shapes)))
    fixed = tuple(b.const(x) for x in data)
    registers, offset = [], 0
    for n in shapes:
        registers.append(inputs[offset:offset+n]); offset += n
    registers.reverse()
    total_work = 0
    total_slots = sum(shapes)
    output = None

    def ref(s):
        i = nat(s)
        if i >= len(registers):
            raise InvalidProgram("reference register address")
        return registers[-1-i]

    def coeff(tokens):
        return tuple(b.coeff(c, fixed, params) for c in tokens)

    def axis(src, m, n, rows, outer=1, inner=1):
        nonlocal total_work
        if len(src) != outer*n*inner or len(rows) != m or not outer or not inner:
            raise InvalidProgram("reference operator shape")
        if outer*m*inner > REFERENCE_NODES:
            raise InvalidProgram("reference vector size")
        total_work += outer*inner*sum(map(len, rows))
        if total_work > REFERENCE_TERMS:
            raise InvalidProgram("reference matvec work limit")
        return tuple(b.sum(b.emit("mul", a, src[(batch*n+j)*inner+lane])
                           for j, a in row if b.nodes[a].literal != 0)
                     for batch in range(outer) for row in rows for lane in range(inner))

    def dense(src, m, n, tokens, outer=1, inner=1):
        if m*n != len(tokens) or m*n > REFERENCE_TERMS:
            raise InvalidProgram("reference dense coefficient count")
        cs = coeff(tokens)
        rows = [list(enumerate(cs[i*n:(i+1)*n])) for i in range(m)]
        return axis(src, m, n, rows, outer, inner)

    def packed(src, m, n, ranges, tokens):
        if len(ranges) != m or sum(w for _, w in ranges) != len(tokens):
            raise InvalidProgram("reference packed coefficient count")
        cs = coeff(tokens); k = 0; rows = []
        for start, width in ranges:
            if start + width > n:
                raise InvalidProgram("reference packed column address")
            rows.append(list(zip(range(start, start+width), cs[k:k+width], strict=True)))
            k += width
        return axis(src, m, n, rows)

    for line in lines[2:]:
        ts = line.split(" ")
        if output is not None:
            raise InvalidProgram("reference trailing instruction")
        op = ts[0]
        if op == "output" and len(ts) == 2:
            output = ref(ts[1]); continue
        if op == "copy" and len(ts) == 2:
            v = ref(ts[1])
        elif op == "unary" and len(ts) == 3 and ts[2] in UNARY:
            v = tuple(b.emit(ts[2], a) for a in ref(ts[1]))
        elif op == "sum" and len(ts) == 2:
            v = (b.sum(ref(ts[1])),)
        elif op in {"add", "mul"} and len(ts) == 3 and (v3 or op == "add"):
            a, c = ref(ts[1]), ref(ts[2])
            if len(a) != len(c):
                raise InvalidProgram("reference elementwise shape")
            v = tuple(b.emit(op, x, y) for x, y in zip(a, c, strict=True))
        elif op == "mat" and len(ts) >= 4:
            m, n = map(nat, ts[2:4]); v = dense(ref(ts[1]), m, n, ts[4:])
        elif v3 and op == "gather" and len(ts) >= 2:
            src = ref(ts[1]); ix = tuple(map(nat, ts[2:]))
            if len(ix) > REFERENCE_NODES or any(i >= len(src) for i in ix):
                raise InvalidProgram("reference gather index")
            v = tuple(src[i] for i in ix)
        elif v3 and op == "broadcast" and len(ts) == 3:
            src = ref(ts[1]); n = nat(ts[2])
            if len(src) != 1 or n > REFERENCE_NODES:
                raise InvalidProgram("reference broadcast shape")
            v = src * n
        elif v3 and op == "scatter" and len(ts) >= 3:
            src = ref(ts[1]); n = nat(ts[2]); ix = tuple(map(nat, ts[3:]))
            if len(src) != len(ix) or n > REFERENCE_NODES or any(i >= n for i in ix):
                raise InvalidProgram("reference scatter shape")
            groups = [[] for _ in range(n)]
            for i, a in zip(ix, src, strict=True): groups[i].append(a)
            v = tuple(b.sum(row) for row in groups)
        elif v3 and op == "trisolve" and len(ts) >= 4:
            src = ref(ts[1]); n = nat(ts[2]); side = ts[3]
            count = n*(n+1)//2
            if len(src) != n or side not in {"lower", "upper"} or len(ts[4:]) != count:
                raise InvalidProgram("reference solve shape")
            total_work += count
            if total_work > REFERENCE_TERMS: raise InvalidProgram("reference solve work limit")
            cs = coeff(ts[4:]); rows = []; off = 0
            for i in range(n):
                width = i+1 if side == "lower" else n-i
                rows.append(dict(zip(range(0 if side == "lower" else i, (i+1) if side == "lower" else n), cs[off:off+width], strict=True)))
                off += width
            z = [None]*n
            for i in (range(n) if side == "lower" else reversed(range(n))):
                r = src[i]
                for j,a in rows[i].items():
                    if j != i: r = b.emit("add", r, b.emit("neg", b.emit("mul", a, z[j])))
                z[i] = b.emit("mul", r, b.emit("inv", rows[i][i]))
            v = tuple(z)
        elif v3 and op == "diag" and len(ts) >= 3:
            n = nat(ts[2]); v = packed(ref(ts[1]), n, n, [(i, 1) for i in range(n)], ts[3:])
        elif v3 and op == "csr" and len(ts) >= 5:
            m, n, k = map(nat, ts[2:5])
            if len(ts) != 5+3*k or k > REFERENCE_TERMS or m > REFERENCE_NODES:
                raise InvalidProgram("reference sparse count")
            rows = [[] for _ in range(m)]; prev = (-1, -1)
            for i, j, c in zip(ts[5::3], ts[6::3], ts[7::3], strict=True):
                i, j = nat(i), nat(j)
                if i >= m or j >= n or (i, j) <= prev:
                    raise InvalidProgram("reference sparse address or order")
                rows[i].append((j, coeff([c])[0])); prev = (i, j)
            v = axis(ref(ts[1]), m, n, rows)
        elif v3 and op in {"tri", "band"} and len(ts) >= (4 if op == "tri" else 6):
            if op == "tri":
                m = n = nat(ts[2]); side = ts[3]
                if side not in {"upper", "lower"}:
                    raise InvalidProgram("reference triangle side")
                lo, hi = (n, 0) if side == "lower" else (0, n)
                tokens = ts[4:]
            else:
                m, n, lo, hi = map(nat, ts[2:6]); tokens = ts[6:]
            if m > REFERENCE_NODES:
                raise InvalidProgram("reference row limit")
            ranges = [(min(n, max(0, i-lo)), min(n, i+hi+1)-min(n, max(0, i-lo))) for i in range(m)]
            v = packed(ref(ts[1]), m, n, ranges, tokens)
        elif v3 and op == "block" and len(ts) >= 3:
            k = nat(ts[2]); end = 3+2*k
            if len(ts) < end:
                raise InvalidProgram("reference block shape count")
            ranges = []; n = 0
            for a, c in zip(ts[3:end:2], ts[4:end:2], strict=True):
                a, c = nat(a), nat(c)
                if not a or not c or len(ranges)+a > REFERENCE_NODES or n+c > LIMIT:
                    raise InvalidProgram("reference block shape")
                ranges.extend([(n, c)]*a); n += c
            v = packed(ref(ts[1]), len(ranges), n, ranges, ts[end:])
        elif v3 and op == "batchmat" and len(ts) >= 6:
            m, n, o, i = map(nat, ts[2:6]); v = dense(ref(ts[1]), m, n, ts[6:], o, i)
        elif v3 and op == "lowrank" and len(ts) >= 5:
            m, n, k = map(nat, ts[2:5]); end = 5+m*k
            mid = dense(ref(ts[1]), k, n, ts[end:]); v = dense(mid, m, k, ts[5:end])
        elif v3 and op == "kron" and len(ts) >= 6:
            ma, na, mb, nb = map(nat, ts[2:6]); end = 6+ma*na
            if not min(ma, na, mb, nb):
                raise InvalidProgram("reference Kronecker dimensions")
            mid = dense(ref(ts[1]), mb, nb, ts[end:], na, 1)
            v = dense(mid, ma, na, ts[6:end], 1, mb)
        else:
            raise InvalidProgram(f"unsupported reference instruction: {op}")
        total_slots += len(v)
        if len(b.nodes) > REFERENCE_NODES or total_slots > REFERENCE_NODES:
            raise InvalidProgram("reference graph limit")
        registers.append(v)
    if output is None:
        raise InvalidProgram("reference missing output")
    last = list(range(len(b.nodes)))
    for i, node in enumerate(b.nodes):
        for r in node.reads():
            last[r] = i
    for r in output:
        last[r] = len(b.nodes)
    return Plan(tuple(b.nodes), params, inputs, shapes, output, b.shared, b.folded, tuple(last))
