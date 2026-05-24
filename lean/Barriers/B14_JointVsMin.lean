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
    MCSP (F (T1, s1) (T2, s2)).1 (F (T1, s1) (T2, s2)).2
      ↔ (MCSP T1 s1 ∨ MCSP T2 s2)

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

/-
  PROVABLE SUB-RESULT: concatenation-style F's cannot be OR-combiners.

  This is a real theorem (not just an axiom-stub). We prove that the most
  natural construction — output (T_1 || T_2, g(s_1, s_2)) for some
  poly-time g — provably fails for MCSP.

  Setup: CircuitSize is axiomatized; concatenation bounds and existence
  of truth tables with various complexities are axioms; from these we
  derive impossibility for concatenation-style F.
-/

section ConcatImpossibility

/-- The actual circuit size of a truth table. -/
opaque CircuitSize : TruthTable → Nat

/-- MCSP interpreted via CircuitSize: T has circuit ≤ s iff CircuitSize T ≤ s. -/
axiom HasSmallCircuit_iff : ∀ T s, HasSmallCircuit T s ↔ CircuitSize T ≤ s

/-- Truth-table concatenation. -/
axiom concat : TruthTable → TruthTable → TruthTable

/-- Lower bound on concatenation: the joint is at least as hard as either piece. -/
axiom concat_ge_left : ∀ T1 T2, CircuitSize T1 ≤ CircuitSize (concat T1 T2)
axiom concat_ge_right : ∀ T1 T2, CircuitSize T2 ≤ CircuitSize (concat T1 T2)

/-- Upper bound on self-concatenation: doubling a truth table only adds a small constant. -/
axiom concat_self_le : ∀ T, CircuitSize (concat T T) ≤ CircuitSize T + 1

/-- For every k in a wide range, there exists a truth table of that circuit size. -/
axiom exists_truth_table_of_complexity :
  ∀ k : Nat, ∃ T : TruthTable, CircuitSize T = k

/-- A "concatenation-style" OR combiner: F's truth-table output is always
    the concatenation of inputs; only the threshold may depend on inputs. -/
def IsConcatStyle (F : Combiner) (g : Nat → Nat → Nat) : Prop :=
  ∀ T1 T2 s1 s2,
    F (T1, s1) (T2, s2) = (concat T1 T2, g s1 s2)

/-- THEOREM (provable): no concatenation-style F can be an OR combiner.

    Proof idea: Fix some s_1, s_2 and pick T_small fitting at s_1 (so it's
    MCSP-yes). Then for any "hard" T_hard with CircuitSize > s_2 (so it's
    MCSP-no), OR is T. So MCSP(concat T_small T_hard, g(s_1, s_2)) = T,
    forcing g(s_1, s_2) ≥ CircuitSize(concat T_small T_hard) ≥ CircuitSize(T_hard).
    Vary T_hard to arbitrarily large complexity: g(s_1, s_2) ≥ K for every
    K > s_2. But g(s_1, s_2) is a fixed natural number. Contradiction. -/
theorem no_concat_or_combiner :
    ¬ ∃ (F : Combiner) (g : Nat → Nat → Nat),
      IsConcatStyle F g ∧ IsORCombiner F := by
  rintro ⟨F, g, hconcat, hor⟩
  -- Pick a "small" truth table T_small with CircuitSize = 5.
  obtain ⟨T_small, hT_small⟩ := exists_truth_table_of_complexity 5
  -- Pick a "hard" truth table with CircuitSize = g 5 0 + 1.
  obtain ⟨T_hard, hT_hard⟩ := exists_truth_table_of_complexity (g 5 0 + 1)
  -- Apply OR property at (T_small, 5), (T_hard, 0).
  have hF := hor T_small T_hard 5 0
  rw [hconcat T_small T_hard 5 0] at hF
  -- hF : MCSP (concat T_small T_hard) (g 5 0) ↔ (MCSP T_small 5 ∨ MCSP T_hard 0)
  unfold MCSP at hF
  rw [HasSmallCircuit_iff, HasSmallCircuit_iff, HasSmallCircuit_iff] at hF
  -- RHS holds via left disjunct: CircuitSize T_small = 5 ≤ 5.
  have hL : CircuitSize T_small ≤ 5 := hT_small ▸ Nat.le_refl 5
  have hC : CircuitSize (concat T_small T_hard) ≤ g 5 0 := hF.mpr (Or.inl hL)
  -- But CircuitSize (concat T_small T_hard) ≥ CircuitSize T_hard = g 5 0 + 1.
  have hC_ge : CircuitSize T_hard ≤ CircuitSize (concat T_small T_hard) :=
    concat_ge_right T_small T_hard
  rw [hT_hard] at hC_ge
  omega

/-- A more general notion: F's truth-table output "preserves max complexity"
    if its CircuitSize is at least CircuitSize T_2 (or T_1) up to a constant.

    This captures any F that "fully encodes" both inputs into its output. -/
def IsMaxPreserving (F : Combiner) : Prop :=
  ∃ c : Nat,
    ∀ T1 T2 s1 s2,
      CircuitSize T2 ≤ CircuitSize (F (T1, s1) (T2, s2)).1 + c

/-
  CONDITIONAL GENERALIZATION: If F is max-preserving, then F being an OR
  combiner implies a poly-time lower bound on CircuitSize, which would
  give a partial poly-time MCSP-like algorithm.

  The full generalization "no max-preserving F is an OR combiner" is
  NOT provable in our axiomatization without additional assumptions
  about how F's threshold can grow. Specifically, the threshold can
  depend adaptively on T_2, so the "vary T_hard to arbitrary CircuitSize"
  trick that works for concat doesn't directly extend.

  We state this generalization as a *conjecture* (axiom), and derive
  the lower-bound consequence as a real theorem.
-/

/-- Threshold-extraction function: given an OR combiner F, the threshold
    it outputs for inputs (T_small, s_small, T_2, s_2). -/
def extractThreshold (F : Combiner) (T_small : TruthTable) (s_small : Nat) :
    TruthTable → Nat → Nat :=
  fun T2 s2 => (F (T_small, s_small) (T2, s2)).2

/-- PROVABLE consequence of max-preserving + OR combiner: the extracted
    threshold is a poly-time lower bound on CircuitSize (up to additive c). -/
theorem max_preserving_OR_gives_circuit_lower_bound
    {F : Combiner} (hMP : IsMaxPreserving F) (hor : IsORCombiner F)
    (T_small : TruthTable) (s_small : Nat)
    (hMCSP_yes : CircuitSize T_small ≤ s_small) :
    ∃ c : Nat, ∀ T2 s2,
      CircuitSize T2 ≤ extractThreshold F T_small s_small T2 s2 + c := by
  obtain ⟨c, hMP_c⟩ := hMP
  refine ⟨c, fun T2 s2 => ?_⟩
  -- Apply OR property: with T_small MCSP-yes, OR is True.
  have hF := hor T_small T2 s_small s2
  unfold MCSP at hF
  rw [HasSmallCircuit_iff, HasSmallCircuit_iff, HasSmallCircuit_iff] at hF
  have hRHS : CircuitSize T_small ≤ s_small ∨ CircuitSize T2 ≤ s2 := Or.inl hMCSP_yes
  -- CircuitSize T_out ≤ s_out
  have hC : CircuitSize (F (T_small, s_small) (T2, s2)).1 ≤
            (F (T_small, s_small) (T2, s2)).2 := hF.mpr hRHS
  -- Max-preserving: CircuitSize T2 ≤ CircuitSize T_out + c
  have hMP_inst := hMP_c T_small T2 s_small s2
  -- Combine: CircuitSize T2 ≤ CircuitSize T_out + c ≤ s_out + c
  unfold extractThreshold
  omega

/-- The CONJECTURE (not provable in this Lean framework): no max-preserving
    F can be an OR combiner. The above theorem shows max-preserving F
    *gives* a poly-time lower-bound algorithm for CircuitSize; by results
    from meta-complexity (Hirahara, Allender-Ilango), this is conjectured
    to be impossible. -/
axiom no_max_preserving_or_combiner_conjecture :
  ¬ ∃ F : Combiner, IsMaxPreserving F ∧ IsORCombiner F

/-
  PROVABLE GENERALIZATION: Any max-preserving F whose threshold is
  bounded by a fixed function of (s_1, s_2) — not depending on T_1, T_2 —
  fails. This strictly generalizes no_concat_or_combiner (which has g
  depending only on s's by definition).

  The key insight: it's not concatenation that kills F, but the
  independence of g from T_1, T_2. Any F with input-independent
  thresholds + max-preserving output fails.
-/

/-- F has a (T_1, T_2)-independent threshold: (F output).2 depends only
    on (s_1, s_2), not on (T_1, T_2). This is a structural property
    distinct from concat's specific output shape. -/
def HasInputIndependentThreshold (F : Combiner) : Prop :=
  ∃ g : Nat → Nat → Nat,
    ∀ T1 T2 s1 s2,
      (F (T1, s1) (T2, s2)).2 = g s1 s2

/-- THEOREM (generalizes no_concat_or_combiner):
    No F with input-independent threshold AND max-preserving output can
    be an OR combiner.

    Note: every concat-style F is automatically input-independent in
    threshold (g depends only on s's) AND max-preserving (by concat_ge_right).
    So this theorem implies no_concat_or_combiner. -/
theorem no_threshold_independent_max_preserving_or_combiner :
    ¬ ∃ F : Combiner,
      HasInputIndependentThreshold F ∧
      IsMaxPreserving F ∧
      IsORCombiner F := by
  rintro ⟨F, ⟨g, hg⟩, ⟨c, hMP⟩, hor⟩
  -- Pick T_small with CircuitSize = 5.
  obtain ⟨T_small, hT_small⟩ := exists_truth_table_of_complexity 5
  -- Pick T_hard with CircuitSize = g 5 0 + c + 1.
  -- This is > g 5 0 + c, which is the key.
  obtain ⟨T_hard, hT_hard⟩ := exists_truth_table_of_complexity (g 5 0 + c + 1)
  -- Apply OR property at (T_small, 5), (T_hard, 0).
  have hF := hor T_small T_hard 5 0
  unfold MCSP at hF
  rw [HasSmallCircuit_iff, HasSmallCircuit_iff, HasSmallCircuit_iff] at hF
  -- Left disjunct holds: T_small fits at threshold 5.
  have hL : CircuitSize T_small ≤ 5 := hT_small ▸ Nat.le_refl 5
  have hC : CircuitSize (F (T_small, 5) (T_hard, 0)).1 ≤
            (F (T_small, 5) (T_hard, 0)).2 := hF.mpr (Or.inl hL)
  -- The threshold is g 5 0 by independence.
  rw [hg T_small T_hard 5 0] at hC
  -- Max-preserving: CircuitSize T_hard ≤ CircuitSize (F output).1 + c.
  have hMP_inst := hMP T_small T_hard 5 0
  rw [hT_hard] at hMP_inst
  -- Combining: g 5 0 + c + 1 ≤ CircuitSize (F output).1 + c ≤ g 5 0 + c.
  omega

/-- COROLLARY: no_concat_or_combiner follows from the generalization.

    Every IsConcatStyle F is automatically max-preserving (by concat_ge_right)
    and has input-independent threshold (by definition). -/
theorem no_concat_or_combiner_via_generalization :
    ¬ ∃ (F : Combiner) (g : Nat → Nat → Nat),
      IsConcatStyle F g ∧ IsORCombiner F := by
  rintro ⟨F, g, hconcat, hor⟩
  apply no_threshold_independent_max_preserving_or_combiner
  refine ⟨F, ?_, ?_, hor⟩
  · -- Input-independent threshold
    refine ⟨g, ?_⟩
    intro T1 T2 s1 s2
    rw [hconcat T1 T2 s1 s2]
  · -- Max-preserving (with c = 0)
    refine ⟨0, ?_⟩
    intro T1 T2 s1 s2
    rw [hconcat T1 T2 s1 s2]
    simpa using concat_ge_right T1 T2

end ConcatImpossibility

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
