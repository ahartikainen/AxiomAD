"""Offline comparison with compiled BridgeStan 2.9 / Stan 2.40 models.

Uses the direct C ABI, no optional BridgeStan Python dependencies. Requires
NumPy and a compiled AxiomAD release cdylib. Does not compile models. Verify
full/proportional absolute target values BEFORE recording timing results.
See --help. Phase timers are diagnostic, not part of the uninstrumented run.
"""
import argparse
import ctypes as C
import json
from pathlib import Path
import platform
import re
import statistics
import subprocess
import sys
import time
import tempfile
import numpy as np

D = C.POINTER(C.c_double)
P = C.c_void_p
E = C.POINTER(P)


class BridgeNative:
    def __init__(self, path, data, *, require_hessian=True):
        self.lib = C.CDLL(str(Path(path).resolve()), mode=C.RTLD_LOCAL)
        self.model = None
        signatures = {
            'bs_model_construct': ([C.c_char_p, C.c_uint, E], P),
            'bs_model_destruct': ([P], None),
            'bs_free_error_msg': ([P], None),
            'bs_model_info': ([P], C.c_char_p),
            'bs_param_unc_names': ([P], C.c_char_p),
            'bs_param_unc_num': ([P], C.c_int),
            'bs_log_density_gradient': ([P, C.c_bool, C.c_bool, D, D, D, E], C.c_int),
            'bs_log_density_hessian_vector_product': ([P, C.c_bool, C.c_bool, D, D, D, D, E], C.c_int),
        }
        for name, (args, ret) in signatures.items():
            f = getattr(self.lib, name)
            f.argtypes, f.restype = args, ret
        err = P()
        self.model = self.lib.bs_model_construct(str(Path(data).resolve()).encode(), 1234, C.byref(err))
        if not self.model:
            self.fail(err)
        self.info = self.lib.bs_model_info(self.model).decode()
        self.names = self.lib.bs_param_unc_names(self.model).decode().split(',')
        self.n = self.lib.bs_param_unc_num(self.model)
        if (self.n != len(self.names) or 'Stan version: 2.40.0' not in self.info
                or (require_hessian and 'BRIDGESTAN_AD_HESSIAN=true' not in self.info)):
            self.close()
            raise RuntimeError('invalid names, Stan version, or nested AD disabled')

    def fail(self, err):
        msg = C.string_at(err).decode('utf-8', 'replace') if err.value else 'unknown BridgeStan error'
        if err.value:
            self.lib.bs_free_error_msg(err)
        raise RuntimeError(msg)

    def call(self, x, v=None, *, propto=True):
        x = np.ascontiguousarray(x, dtype=np.float64)
        if x.shape != (self.n,):
            raise ValueError('invalid parameter shape')
        result = np.empty(self.n, dtype=np.float64)
        val, err = C.c_double(), P()
        args = [self.model, propto, True, x.ctypes.data_as(D)]
        if v is not None:
            v = np.ascontiguousarray(v, dtype=np.float64)
            if v.shape != (self.n,):
                raise ValueError('invalid direction shape')
            args.append(v.ctypes.data_as(D))
        f = self.lib.bs_log_density_gradient if v is None else self.lib.bs_log_density_hessian_vector_product
        status = f(*args, C.byref(val), result.ctypes.data_as(D), C.byref(err))
        if status != 0:
            self.fail(err)
        return val.value, result

    def close(self):
        if self.model:
            self.lib.bs_model_destruct(self.model)
            self.model = None

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()



MODES=("full","proportional","prepared-full")


def compare(root, stanc, name, samples, repeats):
    from native import PreparedNative
    from stan_mir import lower_mir
    src=root/(name+".stan"); data=root/(name+".json"); so=root/(name+"_model.so")
    raw_data=json.loads(data.read_text())
    with tempfile.TemporaryDirectory() as tmp:
        mir=subprocess.check_output([str(stanc),"--O0","--debug-mir","--o="+str(Path(tmp)/"model.hpp"),str(src)],text=True,timeout=120)
    results=[]
    with BridgeNative(so,data) as stan:
        rng=np.random.default_rng(140029)
        xs=rng.uniform(-1,1,(samples,stan.n)); vs=rng.uniform(-1,1,xs.shape)
        for mode in MODES:
            t=time.perf_counter_ns(); lowered=lower_mir(mir,raw_data,target_mode=mode)
            with PreparedNative(lowered.text,lowered.data) as native:
                prepare_ns=time.perf_counter_ns()-t
                names=[re.sub(r"\[(\d+)\]",r".\1",n) for n in lowered.param_names]
                if names!=stan.names: raise ValueError(f"Parameter order mismatch: {names!r} vs {stan.names!r}")
                propto=mode=="proportional"; errors={k:0. for k in ("value","gradient","hvp","jvp")}
                p=stan.n; width=len(native._src); ptr=C.c_void_p
                prof=native._lib.axd_profile
                prof.argtypes=[ptr,D,C.c_size_t,D,C.c_size_t,C.POINTER(C.c_uint64),ptr,C.c_size_t]; prof.restype=C.c_int32
                tm=(C.c_uint64*4)(); phase_names=("init","forward","reverse","finish")
                for x,v in zip(xs,vs,strict=True):
                    got=native.run(x,[1.],direction=v)
                    val,g=stan.call(x,propto=propto); val2,h=stan.call(x,v,propto=propto)
                    np.testing.assert_allclose(val,val2,rtol=1e-8,atol=1e-8)
                    for field,a,b in (("value",got.value[0],val),("gradient",got.gradient,g),("hvp",got.hvp,h),("jvp",got.jvp[0],np.dot(g,v))):
                        np.testing.assert_allclose(a,b,rtol=1e-8,atol=1e-8,equal_nan=False)
                        errors[field]=max(errors[field],float(np.max(np.abs(np.asarray(a)-np.asarray(b)),initial=0.)))
                    # Profiling must return the identical result as the ordinary path.
                    gv,gg=native.log_density_gradient(x,[1.])
                    np.testing.assert_allclose(gv,val,rtol=1e-8,atol=1e-8)
                    np.testing.assert_allclose(gg,g,rtol=1e-8,atol=1e-8)
                    expected=tuple(native._dst)
                    if prof(native._handle,native._src,width,native._dst,width,tm,native._error,len(native._error)): raise RuntimeError(native._error.value)
                    assert tuple(native._dst)==expected
                times={k:[] for k in ("axiomad_full_six","axiomad_raw_abi","axiomad_gradient","axiomad_gradient_raw_abi","stan_gradient","stan_gradient_and_hvp")}
                phases={k:[] for k in phase_names}
                for repeat in range(repeats):
                    for j,(x,v) in enumerate(zip(xs,vs,strict=True)):
                        # Prepack the raw ABI inputs outside its timer.
                        native._src[:]=(*x,1.,*v,1.,0.,0.)
                        def raw():
                            if native._lib.axd_run(native._handle,native._src,width,native._dst,width,native._error,len(native._error)): raise RuntimeError(native._error.value)
                        native._gradient_src[:]=(*x,1.)
                        def raw_gradient():
                            if native._lib.axd_gradient(native._handle,native._gradient_src,p+1,native._gradient_dst,p+1,native._error,len(native._error)): raise RuntimeError(native._error.value)
                        fns=(lambda:native.run(x,[1.],direction=v),raw,lambda:native.log_density_gradient(x,[1.]),raw_gradient,lambda:stan.call(x,propto=propto),lambda:(stan.call(x,propto=propto),stan.call(x,v,propto=propto)))
                        for k in range(len(fns)):
                            i=(k+repeat+j)%len(fns); t=time.perf_counter_ns(); fns[i](); times[list(times)[i]].append(time.perf_counter_ns()-t)
                        if prof(native._handle,native._src,width,native._dst,width,tm,native._error,len(native._error)): raise RuntimeError(native._error.value)
                        for k,vv in zip(phase_names,tm,strict=True): phases[k].append(vv)
                result=dict(model=name,n=raw_data.get("N",raw_data.get("J")),mode=mode,params=p,stan_info=stan.info,points=samples,repeats=repeats,prepare_ns=prepare_ns,
                            wire_instructions=len(lowered.text.splitlines())-3,wire_data=len(lowered.data),max_absolute_errors=errors,
                            median_ns={k:statistics.median(v) for k,v in times.items()},phase_median_ns={k:statistics.median(v) for k,v in phases.items()})
                print(json.dumps(result),flush=True);results.append(result)
    return results


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stanc",type=Path,required=True);p.add_argument("--models",type=Path,required=True);p.add_argument("--names",nargs="+",required=True)
    p.add_argument("--output",type=Path,required=True);p.add_argument("--samples",type=int,default=50);p.add_argument("--repeats",type=int,default=20)
    args=p.parse_args();report=dict(stanc=subprocess.check_output([str(args.stanc),"--version"],text=True).strip(),platform=platform.platform(),results=[])
    if "2.40.0" not in report["stanc"] or not 1<=args.samples<=1000 or not 1<=args.repeats<=1000: raise ValueError("unsupported compiler or benchmark size")
    for name in args.names:
        report["results"].extend(compare(args.models,args.stanc,name,args.samples,args.repeats))
        args.output.write_text(json.dumps(report,indent=2)+"\n")

if __name__=="__main__": main()
