#!/usr/bin/env bash
# Run from the checkout after lean-action installs the pinned toolchain.
set -euo pipefail
pin=$(cat lean-toolchain)
export ELAN_TOOLCHAIN="$pin"
elan default "$pin"
# The native and research auditors execute outside the checkout. Verify that
# Elan can resolve both tools there, before expensive dependency builds.
(
  cd "${RUNNER_TEMP:?RUNNER_TEMP is required}"
  version=$(lean --version)
  printf '%s\n' "$version"
  grep -Fq 'commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,' <<< "$version"
  lake --version
)
printf 'ELAN_TOOLCHAIN=%s\n' "$pin" >> "${GITHUB_ENV:?GITHUB_ENV is required}"
