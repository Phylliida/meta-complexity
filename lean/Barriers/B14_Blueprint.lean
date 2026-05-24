/-
  BLUEPRINT for B14_JointVsMin.lean

  This file imports B14 and provides a structural overview of the
  theorems and their dependencies. No new proofs — just organization
  and documentation of what's been proven.

  Read this file alongside B14_JointVsMin.lean for a clear picture of:
  - Which theorems are unconditional (depend only on framework axioms)
  - Which are conditional (depend on conjecture-axioms)
  - The logical dependency graph
-/

import Barriers.B14_JointVsMin

namespace Barriers.B14.Blueprint

/-
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
  TIER 1: ELEMENTARY IMPOSSIBILITIES (unconditional, no poly-time)
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

  These are proven using only structural axioms about CircuitSize and
  exists_truth_table_of_complexity. No conjecture-axioms invoked.
-/

-- No concatenation-style OR combiner can exist
example := @Barriers.B14.no_concat_or_combiner

-- Generalization: no threshold-independent + max-preserving OR combiner
example := @Barriers.B14.no_threshold_independent_max_preserving_or_combiner

-- Corollary: no_concat is subsumed by the generalization
example := @Barriers.B14.no_concat_or_combiner_via_generalization

/-
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
  TIER 2: STRUCTURAL CONSEQUENCES (unconditional, but only show
  consequences, not impossibilities)
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

  These show that OR-combiners with various structural properties have
  specific algorithmic consequences.
-/

-- Max-preserving + OR → poly-time CircuitSize approximator (upper bound)
example := @Barriers.B14.max_preserving_OR_gives_circuit_lower_bound

-- Sum-bounded + OR → poly-time CircuitSize approximator (related to 2×)
example := @Barriers.B14.sum_bounded_OR_gives_circuit_upper_bound

-- Combined: max-preserving + sum-bounded + OR → two-sided primitive
example := @Barriers.B14.combined_two_sided_approximation

-- Tight + max-preserving + OR → tight CircuitSize approximator (additive)
example := @Barriers.B14.max_preserving_tight_OR_gives_approximation

-- Such F decides Gap-MCSP-additive-c
example := @Barriers.B14.tight_max_preserving_decides_gap_mcsp

-- OR-combiner + MCSP-no first input → derives MCSP decider
example := @Barriers.B14.derived_decider_correct

/-
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
  TIER 3: CONDITIONAL IMPOSSIBILITIES (depend on conjecture-axioms)
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

  These rely on standard meta-complexity hypotheses, stated as axioms.
-/

-- Conditional on no_gap_mcsp_decision_procedure: no tight max-preserving OR-combiner
example := @Barriers.B14.no_max_preserving_tight_or_combiner

-- Conditional on mcsp_not_in_P + polytime_bounded_derived_decider (defensible):
-- no poly-time F with BOUNDED OUTPUT is an OR-combiner. The bounded-output
-- restriction makes this a real impossibility result, not just an
-- axiomatization in disguise.
example := @Barriers.B14.no_polytime_bounded_or_combiner

/-
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
  TIER 4: STILL-OPEN CONJECTURES
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

  These are stated as axioms — they are the actual open problems in
  meta-complexity that this whole edifice tries to address.
-/

-- The full conjecture: no OR combiner exists at all (any structure)
example := @Barriers.B14.joint_vs_min_conjecture

-- Weakening 1: no max-preserving OR combiner
example := @Barriers.B14.no_max_preserving_or_combiner_conjecture

-- Hirahara-style: Gap-MCSP-additive-O(1) is undecidable
example := @Barriers.B14.no_gap_mcsp_decision_procedure

-- Standard: MCSP ∉ P
example := @Barriers.B14.mcsp_not_in_P

/-
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
  DEPENDENCY GRAPH (informal)
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

  no_concat_or_combiner            ← (concat axioms + ∃ TT of complexity k)
       ↓
  no_threshold_independent_max_preserving_or_combiner (generalizes)
       ↓
  no_concat_or_combiner_via_generalization (corollary)

  max_preserving_OR_gives_circuit_lower_bound  ← (max-preserving + OR)
       ↓ (+ tightness)
  max_preserving_tight_OR_gives_approximation
       ↓
  tight_max_preserving_decides_gap_mcsp
       ↓ (+ no_gap_mcsp axiom)
  no_max_preserving_tight_or_combiner

  derived_decider_correct  ← (OR-combiner + MCSP-no input)
       ↓ (+ polytime axioms + mcsp_not_in_P)
  no_polytime_or_combiner

  sum_bounded_OR_gives_circuit_upper_bound  ← (sum-bounded + OR)
       ↓ (with max-preserving)
  combined_two_sided_approximation

  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
  SUMMARY
  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

  13 real theorems, no sorries.
  5 conjecture-axioms (open problems / standard hypotheses).
  6 structural axioms (CircuitSize/concat/existence facts).

  Honest framing:
  - Tier 1 (4 theorems): real unconditional impossibilities for specific
    F-classes. These are the most solid results.
  - Tier 2 (6 theorems): real conditional structural consequences.
    No conjectures, just "if F has property X then Y follows."
  - Tier 3 (2 theorems): conditional impossibilities. Real proofs given
    the conjecture-axioms. The conjecture-axioms encode standard
    meta-complexity hypotheses. NOTE: polytime_derived_decider is
    essentially the conjecture in disguise — see B14's docstring.

  Most credible single result: no_threshold_independent_max_preserving_or_combiner
  (Tier 1). Unconditional, machine-checked impossibility for a substantive
  F-class containing concat-style, bitwise-OR-style, and bitwise-AND-style
  constructions.
-/

end Barriers.B14.Blueprint
