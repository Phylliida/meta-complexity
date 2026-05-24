/-
  Barrier 3: Worst-Case to Average-Case Barrier (Feigenbaum-Fortnow,
  Bogdanov-Trevisan)

  STATEMENT:
    If an NP-complete language admits a non-adaptive polynomial-query
    worst-case-to-average-case reduction, then the polynomial hierarchy
    collapses to Σ_3.
-/

import Barriers.Basic

namespace Barriers.B03

/-- A predicate "L has a non-adaptive poly-query WCAC reduction." Opaque. -/
opaque HasNonAdaptiveWCAC : Lang → Prop

/-- A predicate "L is NP-complete (under poly-time many-one reductions)." Opaque. -/
opaque IsNPComplete : Lang → Prop

/-- "PH collapses to Σ_3" — i.e., PH ⊆ Σ_3^p. -/
def PHCollapsesToSigma3 : Prop :=
  ∀ L, PH L → SigmaP 3 L

/-- Bogdanov-Trevisan 2003 (axiomatic form):
    Non-adaptive WCAC for any NP-complete language collapses PH to Σ_3. -/
axiom bogdanov_trevisan :
  ∀ L, IsNPComplete L → HasNonAdaptiveWCAC L → PHCollapsesToSigma3

/-- The barrier: any proof of P ≠ NP that goes through non-adaptive WCAC
    reductions on NP-complete languages must accept PH collapsing to Σ_3.

    Since PH is widely believed not to collapse, this rules out such a
    proof strategy (under standard conjectures). -/
theorem WCAC_barrier {L : Lang} (hnpc : IsNPComplete L) (hwcac : HasNonAdaptiveWCAC L) :
    PHCollapsesToSigma3 :=
  bogdanov_trevisan L hnpc hwcac

end Barriers.B03
