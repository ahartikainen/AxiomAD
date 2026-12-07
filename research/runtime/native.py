"""Experimental versioned Python binding to AxiomAD's precompiled Rust engine.

No subprocess per evaluation and no model-specific compilation. Inputs are
flat binary64 vectors in wire order. Each instance owns a reusable native
workspace; concurrent calls on that instance are serialized. Separate instances
may execute concurrently. This is not a formally verified machine binding.
"""
import ctypes as C
from dataclasses import dataclass
import os
from pathlib import Path
import sys
import threading

from axiomad_v2 import InvalidProgram, DomainError

ABI_VERSION = 1
FIELDS = ("value", "jvp", "gradient", "hvp", "input_gradient", "input_hvp")


def default_library():
    if os.getenv("AXIOMAD_NATIVE_LIBRARY"):
        return Path(os.environ["AXIOMAD_NATIVE_LIBRARY"])
    name = ("axiomad_v2.dll" if sys.platform == "win32" else
            "libaxiomad_v2.dylib" if sys.platform == "darwin" else "libaxiomad_v2.so")
    return Path(__file__).parent / "rust" / "target" / "release" / name


def _load(path):
    lib = C.CDLL(str(Path(path).resolve()))
    size = C.c_size_t; ptr = C.c_void_p; double = C.POINTER(C.c_double)
    lib.axd_abi_version.argtypes = []; lib.axd_abi_version.restype = C.c_uint32
    if lib.axd_abi_version() != ABI_VERSION:
        raise RuntimeError("unsupported AxiomAD native ABI version")
    lib.axd_prepare.argtypes = [C.c_char_p, size, double, size, C.c_uint32, ptr, size]
    lib.axd_prepare.restype = ptr
    lib.axd_sizes.argtypes = [ptr, C.POINTER(size)]; lib.axd_sizes.restype = C.c_int32
    lib.axd_run.argtypes = [ptr, double, size, double, size, ptr, size]
    lib.axd_run.restype = C.c_int32
    if hasattr(lib,"axd_gradient"):
        lib.axd_gradient.argtypes = [ptr,double,size,double,size,ptr,size]
        lib.axd_gradient.restype = C.c_int32
    lib.axd_free.argtypes = [ptr]; lib.axd_free.restype = None
    return lib


@dataclass(frozen=True, slots=True)
class NativeResult:
    value: tuple
    jvp: tuple
    gradient: tuple
    hvp: tuple
    input_gradient: tuple
    input_hvp: tuple


class PreparedNative:
    """Prepare one V2/V3 program and reuse the native plan and buffers.

    ``run`` supports arbitrary cotangents and directions. For scalar outputs
    ``log_density_gradient`` and ``hessian_vector`` expose the unconstrained
    target contract used by HMC and numerical optimization. All evaluations
    via run compute all six vectors. The scalar log_density_gradient method
    uses the dedicated first-order executor if the library exports it.
    Reprepare to change fixed data. Reassociation is explicitly opt-in.
    """
    def __init__(self, text, data=(), *, library=None, policy="ordered"):
        self._lock = threading.RLock(); self._handle = None
        if policy not in ("ordered", "reassociate"):
            raise ValueError("unsupported policy")
        wire = text.encode("ascii")
        data = tuple(data)
        if len(data) > 1_000_000 or len(wire) > 64*1024**2:
            raise InvalidProgram("input limit")
        self._lib = _load(library or default_library())
        error = C.create_string_buffer(1024)
        d = (C.c_double*len(data))(*data)
        handle = self._lib.axd_prepare(wire, len(wire), d, len(d), int(policy == "reassociate"), error, len(error))
        if not handle:
            raise InvalidProgram(error.value.decode("utf-8", "replace"))
        self._handle = handle
        try:
            sizes = (C.c_size_t*3)()
            if self._lib.axd_sizes(handle, sizes):
                raise RuntimeError("native shape query failed")
            self.parameter_count, self.input_count, self.output_count = map(int,sizes)
            n = 2*sum(sizes)
            self._src = (C.c_double*n)(); self._dst = (C.c_double*n)()
            self._gradient_src=(C.c_double*(self.parameter_count+self.input_count))()
            self._gradient_dst=(C.c_double*(self.parameter_count+1))()
            self._error = error
        except BaseException:
            self.close()
            raise

    def __copy__(self):
        raise TypeError("native plan ownership cannot be copied")

    def __deepcopy__(self, memo):
        return self.__copy__()

    def __reduce__(self):
        raise TypeError("native handles cannot be pickled; serialize the wire program instead")

    def close(self):
        with self._lock:
            if self._handle:
                self._lib.axd_free(self._handle)
                self._handle = None

    def __enter__(self):
        if not self._handle:
            raise RuntimeError("native plan is closed")
        return self

    def __exit__(self, *_):
        self.close()

    def __del__(self):
        if getattr(self, "_handle", None):
            self.close()

    def run(self, params, inputs, direction=None, seed=None, input_direction=None, seed_direction=None):
        p,n,m = self.parameter_count,self.input_count,self.output_count
        if seed is None:
            if m != 1:
                raise InvalidProgram("nonscalar output requires explicit seed")
            seed = (1.,)
        groups = (params, inputs, (0.,)*p if direction is None else direction, seed,
                  (0.,)*n if input_direction is None else input_direction,
                  (0.,)*m if seed_direction is None else seed_direction)
        with self._lock:
            if not self._handle:
                raise RuntimeError("native plan is closed")
            off = 0
            for values, width in zip(groups, (p,n,p,m,n,m), strict=True):
                values = tuple(values)
                if len(values) != width:
                    raise InvalidProgram("native evaluation shape mismatch")
                self._src[off:off+width] = values
                off += width
            if self._lib.axd_run(self._handle, self._src, len(self._src), self._dst, len(self._dst), self._error, len(self._error)):
                raise DomainError(self._error.value.decode("utf-8", "replace"))
            off = 0; out = []
            for width in (m,m,p,p,n,n):
                out.append(tuple(self._dst[off:off+width])); off += width
            return NativeResult(*out)

    def log_density_gradient(self, params, inputs=(1.,)):
        if self.output_count != 1:
            raise InvalidProgram("scalar target required")
        if not hasattr(self._lib,"axd_gradient"):
            r=self.run(params,inputs)
            return r.value[0],r.gradient
        with self._lock:
            if not self._handle: raise RuntimeError("native plan is closed")
            p,n=self.parameter_count,self.input_count
            params,inputs=tuple(params),tuple(inputs)
            if len(params)!=p or len(inputs)!=n: raise InvalidProgram("native evaluation shape mismatch")
            self._gradient_src[:p]=params; self._gradient_src[p:]=inputs
            if self._lib.axd_gradient(self._handle,self._gradient_src,p+n,self._gradient_dst,p+1,self._error,len(self._error)):
                raise DomainError(self._error.value.decode("utf-8","replace"))
            return self._gradient_dst[0],tuple(self._gradient_dst[1:])

    def hessian_vector(self, params, direction, inputs=(1.,)):
        if self.output_count != 1:
            raise InvalidProgram("scalar target required")
        return self.run(params, inputs, direction=direction).hvp
