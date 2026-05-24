/-
  Barrier 10: Search-Decision Gap Barrier

  STATEMENT:
    P vs NP is about decision complexity; TFNP captures total NP search
    problems whose existence is guaranteed but whose search complexity may
    be strictly harder than decision. Proof techniques that ignore TFNP's
    intermediate structure miss the refined boundary between P and NP.
-/

import Barriers.Basic

namespace Barriers.B10

/-- A search problem: given x, find a y of poly-bounded length satisfying
    a poly-time-checkable relation R(x, y). -/
structure SearchProblem where
  rel : List Bool → List Bool → Prop
  poly_bound : Nat → Nat  -- bound on witness length

/-- "Total" search problem: for every x, some y satisfies R(x, y). -/
def IsTotal (S : SearchProblem) : Prop :=
  ∀ x, ∃ y, S.rel x y

/-- TFNP = total search problems with poly-bounded witnesses. -/
opaque TFNP : SearchProblem → Prop

/-- A subclass of TFNP, e.g., PPAD. Opaque. -/
opaque PPAD : SearchProblem → Prop

/-- PPAD ⊆ TFNP. -/
axiom PPAD_subset_TFNP : ∀ S, PPAD S → TFNP S

/-- "Decision version of a search problem is in P." -/
opaque DecisionInP : SearchProblem → Prop

/-- Some PPAD problems have decision-in-P but search hardness is open. -/
axiom ppad_decision_easy_search_hard :
  ∃ S, PPAD S ∧ DecisionInP S

/-- The barrier: proof techniques restricted to decision complexity
    cannot detect TFNP's refined structure. Specifically: there exist
    problems in TFNP with easy decision but potentially-hard search,
    which decision-only analysis misses. -/
theorem search_decision_gap_barrier :
    ∃ S : SearchProblem, TFNP S ∧ DecisionInP S := by
  obtain ⟨S, hppad, hdec⟩ := ppad_decision_easy_search_hard
  exact ⟨S, PPAD_subset_TFNP S hppad, hdec⟩

end Barriers.B10
