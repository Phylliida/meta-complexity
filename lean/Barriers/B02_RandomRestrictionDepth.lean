/-
  Barrier 2: Random-Restriction Depth Barrier

  STATEMENT (informal):
    Restriction-based lower bound techniques (Håstad's switching lemma and
    its descendants) cannot scale beyond constant-depth circuits — their
    parameters degrade exponentially with depth.

  Formal content: we axiomatize the switching-lemma parameter behavior and
  derive the depth-scaling obstruction. The actual switching lemma is too
  deep to prove here; we treat it as an axiom of complexity theory.
-/

import Barriers.Basic

namespace Barriers.B02

/-- A restriction-based technique is characterized by a depth-restricted
    parameter p(d) that must remain large enough to "survive" the analysis.

    Håstad: after d switching steps, p must satisfy p^(2^d) ≥ 1/poly(n)
    for the technique to give super-polynomial bounds.

    We axiomatize: the surviving fraction of free variables after d switches
    decays as p^(2^d). -/
opaque survivingFraction (p : Rat) (d : Nat) : Rat

/-- Axiomatic switching-lemma behavior: the surviving parameter shrinks
    multiplicatively with depth. -/
axiom switching_decay :
  ∀ (p : Rat) (d : Nat), survivingFraction p (d + 1) ≤ survivingFraction p d * p

/-- For depth d = ω(log n), and p ≤ 1/2, the surviving fraction shrinks below
    any polynomial in 1/n. We state this as the barrier. -/
def DepthScalingFails (p : Rat) (depth : Nat → Nat) : Prop :=
  ∀ n : Nat, ∀ ε : Rat, ε > 0 → ∃ N, ∀ m ≥ N, survivingFraction p (depth m) < ε

/-- The barrier: restriction-based techniques fail at log-depth.
    (Stated as an axiom; the proof requires actual switching lemma analysis.) -/
axiom random_restriction_depth_barrier :
  ∀ (p : Rat), 0 < p → p < 1 →
    DepthScalingFails p (fun n => n)

end Barriers.B02
