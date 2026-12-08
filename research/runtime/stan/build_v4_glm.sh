#!/usr/bin/env bash
# Build separate, provenance-recorded O2/O3 and nested-AD O3 fixtures.
# Usage: bash build_v4_glm.sh BRIDGESTAN_DIR CMDSTAN_DIR STANC_BINARY NEW_OUTPUT_DIR
set -euo pipefail
if [[ $# != 4 ]]; then
    echo "Usage: $0 BRIDGESTAN_DIR CMDSTAN_DIR STANC_BINARY NEW_OUTPUT_DIR" >&2
    exit 2
fi
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
bs=$(realpath "$1")
stan=$(realpath "$2")
stanc=$(realpath "$3")
# A fresh directory avoids stale model or bridge objects after changing flags.
mkdir "$4"
out=$(cd "$4" && pwd)
cxx=${CXX:-clang++}
"$stanc" --version | tee "$out/stanc-version.txt"
grep -q 'v2.40.0' "$out/stanc-version.txt"
"$cxx" --version > "$out/cxx-version.txt"
cd "$bs"
for mode in o2 o3 ad_o3; do
    o=3
    ad=""
    [[ $mode == o2 ]] && o=2
    [[ $mode == ad_o3 ]] && ad=true
    for model in fixed glm; do
        if [[ $model == fixed ]]; then
            src="$here/v4_fixed_scale.stan"
        else
            src="$here/v4_glm.stan"
        fi
        stem="$out/${model}_${mode}"
        cp "$src" "$stem.stan"
        # Separate bridge objects for each mode; shared dependency libraries
        # are reused. Command logs retain actual compiler flags.
        make -j1 "STAN=$stan/stan/" "STANC=$stanc" "CXX=$cxx" "O=$o" \
            STANCFLAGS=--O1 "BRIDGESTAN_AD_HESSIAN=$ad" \
            STAN_THREADS= STAN_MPI= STAN_OPENCL= STAN_NO_RANGE_CHECKS= \
            "BRIDGE_O=$out/bridge_${mode}.o" "${stem}_model.so" \
            2>&1 | tee "$stem.log"
    done
done
cd "$out"
sha256sum ./*.stan ./*_model.so ./bridge_*.o > SHA256SUMS.txt
