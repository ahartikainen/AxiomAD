"""Small calibrated plan-cost model; no hardware detection or backend execution.

Times use nanoseconds. A plan must be independently admitted by the numerical
and semantic policy before it may be ranked. This estimates equal work, not ESS.
"""
from dataclasses import dataclass
import math


@dataclass(frozen=True)
class ExecutionCost:
    name: str
    setup_ns: float
    gradient_ns: float
    eligible: bool = True

    def __post_init__(self):
        if not self.name or any(not math.isfinite(x) or x < 0 for x in (self.setup_ns, self.gradient_ns)):
            raise ValueError('invalid plan costs')

    def total_ns(self, evaluations):
        if not isinstance(evaluations, int) or evaluations < 0:
            raise ValueError('nonnegative integer evaluation count required')
        return self.setup_ns + evaluations*self.gradient_ns


def first_profitable_evaluation(baseline, candidate):
    """First integer evaluation count at which candidate is strictly cheaper.

    Returns None if no profitable count exists. If candidate is cheaper at zero
    but slower per evaluation, zero is returned; use total_ns at the planned N.
    Only eligible plans are considered. Costs describe identical workloads.
    """
    if not baseline.eligible or not candidate.eligible:
        return None
    if candidate.setup_ns < baseline.setup_ns:
        return 0
    saved = baseline.gradient_ns-candidate.gradient_ns
    if saved <= 0:
        return None
    return math.floor((candidate.setup_ns-baseline.setup_ns)/saved)+1


def choose_plan(plans, evaluations):
    """Rank only admitted plans; stable tie-break by input order."""
    allowed = [p for p in plans if p.eligible]
    if not allowed:
        raise ValueError('no eligible plans')
    return min(allowed, key=lambda p: p.total_ns(evaluations))


def sampler_seconds(plan, evaluations, other_ns=0.):
    """Equal-transition-work prediction; other_ns is total non-gradient work."""
    if not plan.eligible or not math.isfinite(other_ns) or other_ns < 0:
        raise ValueError('ineligible plan or invalid non-gradient cost')
    return (plan.total_ns(evaluations)+other_ns)*1e-9
