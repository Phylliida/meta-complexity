/-
  Barrier 8: Hardness Magnification Barrier

  STATEMENT:
    For specific meta-complexity problems (MCSP, MKtP, gap variants), even
    weak lower bounds magnify into strong consequences. Therefore "weak"
    bounds are not easier to prove than the strong consequences they imply.
    (McKay-Murray-Williams 2019, Oliveira-Pich-Santhanam.)
-/

import Barriers.Basic

namespace Barriers.B08

/-- A meta-complexity problem (e.g., MCSP, MKtP). Placeholder. -/
def MetaProblem : Type := Unit

/-- A "weak lower bound" predicate: some specific weak lower bound
    on the meta problem. -/
opaque WeakLowerBound : MetaProblem → Prop

/-- A "strong consequence" predicate: e.g., NP ⊄ NC^1, EXP ⊄ P/poly, etc. -/
opaque StrongConsequence : MetaProblem → Prop

/-- The magnification theorem (axiomatic form):
    weak lower bounds imply strong consequences. -/
axiom magnification :
  ∀ Q : MetaProblem, WeakLowerBound Q → StrongConsequence Q

/-- Specific instance: MCSP (Minimum Circuit Size Problem). -/
axiom MCSP : MetaProblem

/-- The barrier: proving even a weak lower bound for MCSP implies a strong
    consequence (e.g., NP ⊄ NC^1), so weak bounds are no easier than strong. -/
theorem hardness_magnification_barrier :
    WeakLowerBound MCSP → StrongConsequence MCSP :=
  magnification MCSP

-- Interpretation: this is a "barrier on optimism" — you can't get the
-- foothold of a small lower bound without simultaneously getting the
-- big result. The naive strategy ("prove something weak first, then scale")
-- doesn't work for meta-complexity problems.

end Barriers.B08
