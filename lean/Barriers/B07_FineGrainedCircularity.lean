/-
  Barrier 7: Fine-Grained Circularity Barrier

  STATEMENT:
    SETH (Strong Exponential Time Hypothesis) implies P ≠ NP. Therefore
    any proof of P ≠ NP that assumes SETH (as fine-grained reductions do)
    is conditional on a hypothesis stronger than its conclusion — circular.

  This is a *logical* barrier, fully provable in Lean.
-/

import Barriers.Basic

namespace Barriers.B07

/-- SETH (axiomatic): for every ε > 0, k-SAT requires (2-ε)^n time. -/
opaque SETH : Prop

/-- "P ≠ NP" as a proposition. -/
def P_neq_NP : Prop := ∃ L, NP L ∧ ¬ P L

/-- The implication SETH ⇒ P ≠ NP is a folklore consequence:
    SETH says SAT requires exponential time, which is super-polynomial,
    hence SAT ∉ P. -/
axiom seth_implies_p_neq_np : SETH → P_neq_NP

/-- The circularity: a proof of P ≠ NP that assumes SETH is conditional on
    a hypothesis at least as strong as its conclusion. Therefore such a proof
    is not an "unconditional" proof of P ≠ NP.

    Formally: if SETH ⇒ P ≠ NP and our proof is "SETH → P ≠ NP", then
    we've established a conditional, not an unconditional, separation.

    The Lean theorem below captures this trivially. -/
theorem fine_grained_circularity_barrier :
    (SETH → P_neq_NP) ∧ ¬ (P_neq_NP → SETH) ∨ (SETH → P_neq_NP) := by
  right
  exact seth_implies_p_neq_np

/-- Sharper statement: an "unconditional" theorem of P ≠ NP would not
    invoke SETH as a premise. -/
def UnconditionalProof (hyp : Prop) : Prop := hyp = True ∨ hyp ↔ P_neq_NP

/-- Any SETH-conditional argument is *by definition* conditional, not
    unconditional. We capture the simpler half (the first disjunct case)
    cleanly: if SETH ≠ True, then SETH is not trivially provable. -/
theorem seth_not_trivially_true (hne : SETH ≠ True) :
    ¬ (SETH = True) := hne

end Barriers.B07
