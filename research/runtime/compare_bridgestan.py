"""Optional independent Stan runtime comparison using BridgeStan.

Requires NumPy, BridgeStan with its matching native toolchain, a release
AxiomAD cdylib and stanc3 v2.40.0. Compile the exact same source for both
backends. Compare absolute target values in matching full/proportional
modes, gradients and HVPs. No runtime
comparison is reported unless correctness checks pass.
"""
import argparse
import json
from pathlib import Path
import platform
import re
import statistics
import subprocess
import time

from native import PreparedNative
from stan_mir import lower_mir


def compare(stan_file, data_file, stanc, *, samples=20, repeats=10, atol=1e-8, rtol=1e-8, library=None, target_mode="full", stan_optimization="--O0"):
    import numpy as np
    import bridgestan as bs
    if not 1<=samples<=1000 or not 1<=repeats<=1000:
        raise ValueError('invalid benchmark sample or repeat count')
    stan_file=Path(stan_file).resolve(); data_file=Path(data_file).resolve()
    stanc=str(Path(stanc).resolve())
    version=subprocess.check_output([stanc,'--version'],text=True,timeout=30).strip()
    if '2.40.0' not in version:
        raise ValueError(f'unsupported MIR compiler: {version}')
    data=json.loads(data_file.read_text())
    start=time.perf_counter_ns()
    mir=subprocess.check_output([stanc,'--O0','--debug-mir',str(stan_file)],text=True,timeout=120)
    if target_mode not in ("full","proportional","prepared-full"): raise ValueError("unsupported target mode")
    if stan_optimization not in ("--O0","--O1","--Oexperimental"): raise ValueError("unsupported Stan optimization")
    lowered=lower_mir(mir,data,target_mode=target_mode)
    propto=target_mode=="proportional"
    with PreparedNative(lowered.text,lowered.data,library=library) as native:
        native_prepare=(time.perf_counter_ns()-start)/1e9
        start=time.perf_counter_ns()
        stan=bs.StanModel(str(stan_file),data=str(data_file),stanc_args=[stan_optimization])
        stan_prepare=(time.perf_counter_ns()-start)/1e9
        names=[re.sub(r'\[(\d+)\]',r'.\1',n) for n in lowered.param_names]
        if names!=list(stan.param_unc_names()) or len(names)!=stan.param_unc_num():
            raise ValueError(f'parameter order mismatch: {names!r} vs {stan.param_unc_names()!r}')
        rng=np.random.default_rng(130029)
        points=rng.uniform(-1,1,(samples,len(names)))
        directions=rng.uniform(-1,1,points.shape)
        max_errors={'value':0.,'gradient':0.,'hvp':0.}
        for x,v in zip(points,directions,strict=True):
            want,grad=stan.log_density_gradient(x,propto=propto,jacobian=True)
            want_h,hvp=stan.log_density_hessian_vector_product(x,v,propto=propto,jacobian=True)
            got=native.run(x,[1.],direction=v)
            gv,gg=native.log_density_gradient(x)
            np.testing.assert_allclose(gv,want,atol=atol,rtol=rtol)
            np.testing.assert_allclose(gg,grad,atol=atol,rtol=rtol)
            np.testing.assert_allclose(want_h,want,atol=atol,rtol=rtol)
            for k,a,b in [('value',got.value[0],want),('gradient',got.gradient,grad),('hvp',got.hvp,hvp)]:
                np.testing.assert_allclose(a,b,atol=atol,rtol=rtol,equal_nan=False)
                max_errors[k]=max(max_errors[k],float(np.max(np.abs(np.asarray(a)-np.asarray(b)),initial=0.)))
        timings={k:[] for k in ('axiomad_full_six','axiomad_gradient','stan_gradient','stan_gradient_and_hvp')}
        # Include Python boundary and result allocation in both backends. Full
        # six-vector evaluation is intentionally labelled, not called gradient-only.
        for _ in range(repeats):
            for x,v in zip(points,directions,strict=True):
                t=time.perf_counter_ns(); native.run(x,[1.],direction=v); timings['axiomad_full_six'].append(time.perf_counter_ns()-t)
                t=time.perf_counter_ns(); native.log_density_gradient(x); timings['axiomad_gradient'].append(time.perf_counter_ns()-t)
                t=time.perf_counter_ns(); stan.log_density_gradient(x,propto=propto,jacobian=True); timings['stan_gradient'].append(time.perf_counter_ns()-t)
                t=time.perf_counter_ns(); stan.log_density_gradient(x,propto=propto,jacobian=True); stan.log_density_hessian_vector_product(x,v,propto=propto,jacobian=True); timings['stan_gradient_and_hvp'].append(time.perf_counter_ns()-t)
        return {'model':stan_file.name,'stanc':version,'stan_info':stan.model_info(),'bridge_version':list(stan.model_version()),
                'platform':platform.platform(),'parameter_names':names,'samples':samples,'repeats':repeats,
                'target_mode':target_mode,'stan_optimization':stan_optimization,'max_absolute_errors':max_errors,'prepare_seconds':{'axiomad_mir_and_prepare':native_prepare,'stan_compile_or_load':stan_prepare},
                'median_ns':{k:statistics.median(v) for k,v in timings.items()},'validated':True}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stan',type=Path);p.add_argument('data',type=Path);p.add_argument('--stanc',type=Path,required=True)
    p.add_argument('--library',type=Path);p.add_argument('--output',type=Path,required=True)
    p.add_argument('--samples',type=int,default=20);p.add_argument('--repeats',type=int,default=10)
    p.add_argument('--target-mode',choices=('full','proportional','prepared-full'),default='full')
    p.add_argument('--stan-optimization',choices=('O0','O1','Oexperimental'),default='O0')
    args=p.parse_args()
    report=compare(args.stan,args.data,args.stanc,samples=args.samples,repeats=args.repeats,library=args.library,target_mode=args.target_mode,stan_optimization="--"+args.stan_optimization)
    args.output.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))


if __name__=='__main__': main()
