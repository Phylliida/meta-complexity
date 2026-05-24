/-
  Barrier 11: Monotone-Non-Monotone Gap Barrier

  STATEMENT:
    Exponential lower bounds in the monotone circuit model do not lift to
    general (non-monotone) circuit lower bounds. Specifically:
      - Razborov 1985: CLIQUE requires exponential monotone circuits.
      - Razborov 1989: MATCHING also requires exponential monotone circuits,
        but MATCHING ∈ P (general circuits of poly size exist).
    Therefore monotone exponential lower bounds cannot imply non-monotone
    super-polynomial lower bounds.
-/

import Barriers.Basic

namespace Barriers.B11

/-- "L has exponential monotone circuit complexity." Opaque. -/
opaque ExpMonotone : Lang → Prop

/-- Matching (perfect bipartite matching) and CLIQUE as named languages. -/
axiom MATCHING : Lang
axiom CLIQUE : Lang

/-- Razborov 1985: CLIQUE requires exponential monotone circuits. -/
axiom razborov_clique : ExpMonotone CLIQUE

/-- Razborov 1989: MATCHING requires exponential monotone circuits. -/
axiom razborov_matching : ExpMonotone MATCHING

/-- MATCHING is in P (folklore: Edmonds 1965, Hopcroft-Karp). -/
axiom matching_in_P : P MATCHING

/-- The barrier: if monotone-exp-hard implied non-P, then MATCHING ∉ P.
    But MATCHING ∈ P. Contradiction. So no such implication exists. -/
theorem monotone_gap_barrier :
    ¬ (∀ L, ExpMonotone L → ¬ P L) := by
  intro himpl
  have hmatch_not_P : ¬ P MATCHING := himpl MATCHING razborov_matching
  exact hmatch_not_P matching_in_P

end Barriers.B11
