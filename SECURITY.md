# Security and trust

This research preview is not a hardened sandbox for untrusted input. Portable
programs contain data-only instructions and are structurally validated, but
resource bounds on JSON, graph sizes and exact-integer growth are not yet
implemented. Do not run arbitrarily large or untrusted inputs in a privileged
process. No network or native code loading is performed by the execution API.

Report security problems privately to the repository maintainer when contact
information is configured. Do not publish an exploit involving another user's
data. Verification claims and trusted components are documented in
`docs/verification.md`.
