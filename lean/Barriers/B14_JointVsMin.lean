/-
  Barrier 14 (candidate, possibly novel framing): Joint-vs-Min Barrier

  STATEMENT (informal):
    MCSP is conjectured to not be closed under OR-truth-table reductions
    to many-one reductions. Equivalently: the natural combining operations
    on truth tables compute joint circuit complexity (one circuit serving
    all candidates) rather than the minimum over candidates.

    This is the structural reason that Hirahara's randomized OR-tt
    reduction (showing MCSP is NP-hard under randomized reductions) does
    NOT immediately derandomize to a poly-time many-one reduction.

  STATUS:
    The conjecture is novel-ish in framing (the "OR-tt closure" question
    for MCSP is studied, but the joint-vs-min framing may be sharper).
    The conjecture itself is open — we cannot prove it in Lean.
-/

import Barriers.Basic

namespace Barriers.B14

/-- A truth table is a finite Boolean sequence. -/
def TruthTable : Type := List Bool

/-- "T has a Boolean circuit of size ≤ s" — opaque, this is what MCSP asks. -/
opaque HasSmallCircuit : TruthTable → Nat → Prop

/-- MCSP membership. -/
def MCSP (T : TruthTable) (s : Nat) : Prop := HasSmallCircuit T s

/-- A combining function takes two MCSP instances and outputs one. -/
abbrev Combiner := (TruthTable × Nat) → (TruthTable × Nat) → (TruthTable × Nat)

/-- "F is computable in polynomial time." Opaque. -/
opaque PolyTime : Combiner → Prop

/-- The OR-tt closure condition: combining two instances into one whose
    membership equals the OR of inputs. -/
def IsORCombiner (F : Combiner) : Prop :=
  ∀ T1 T2 : TruthTable, ∀ s1 s2 : Nat,
    let (T_out, s_out) := F (T1, s1) (T2, s2)
    MCSP T_out s_out ↔ (MCSP T1 s1 ∨ MCSP T2 s2)

/-- The Joint-vs-Min Conjecture: no poly-time OR combiner exists for MCSP.

    Stated as an axiom (it is an OPEN CONJECTURE, not a theorem). -/
axiom joint_vs_min_conjecture :
  ¬ ∃ F : Combiner, PolyTime F ∧ IsORCombiner F

/-- The barrier statement: under the Joint-vs-Min Conjecture, randomized
    OR-tt reductions to MCSP cannot be derandomized to poly-time many-one
    reductions via combining. -/
theorem joint_vs_min_barrier :
    ¬ ∃ F : Combiner, PolyTime F ∧ IsORCombiner F :=
  joint_vs_min_conjecture

-- For contrast: SAT *does* have an OR combiner.
-- We axiomatize this fact (follows from selector-variable construction).

/-- SAT membership predicate (opaque; just a stand-in). -/
opaque SAT_holds : List Bool → Prop

/-- An OR combiner for SAT analogous to ours for MCSP. -/
abbrev SATCombiner := List Bool → List Bool → List Bool

opaque PolyTimeSAT : SATCombiner → Prop

def IsSATORCombiner (F : SATCombiner) : Prop :=
  ∀ φ ψ : List Bool, SAT_holds (F φ ψ) ↔ (SAT_holds φ ∨ SAT_holds ψ)

/-- SAT has a poly-time OR combiner (selector variables construction). -/
axiom sat_has_or_combiner :
  ∃ F : SATCombiner, PolyTimeSAT F ∧ IsSATORCombiner F

/-- The structural asymmetry: SAT is OR-tt-closed; MCSP (conjecturally) is not.

    This is the substantive content of the joint-vs-min observation: a real
    structural difference between SAT and MCSP under reductions. -/
theorem sat_mcsp_or_tt_asymmetry :
    (∃ F : SATCombiner, PolyTimeSAT F ∧ IsSATORCombiner F)
    ∧ ¬ (∃ F : Combiner, PolyTime F ∧ IsORCombiner F) :=
  ⟨sat_has_or_combiner, joint_vs_min_conjecture⟩

-- Stronger interpretation: for SAT, an analogous "OR combiner" trivially
-- exists (just OR the formulas with selector variables). The fact that
-- MCSP plausibly lacks such a combiner is a structural difference
-- between MCSP and other NP-complete problems — and a barrier against
-- using SAT-style reduction techniques for MCSP NP-hardness.

-- For SAT (sketched, not formalized): there IS a poly-time function
-- combine_sat : SAT × SAT → SAT such that combine_sat(φ, ψ) ∈ SAT iff
-- φ ∈ SAT ∨ ψ ∈ SAT. (Build φ ∨ ψ via selector variables.)
-- So SAT has its OR-tt closure equal to many-one closure.
-- MCSP is conjectured NOT to have this property.

end Barriers.B14
