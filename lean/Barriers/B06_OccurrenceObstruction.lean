/-
  Barrier 6: Occurrence Obstruction Barrier (GCT)

  STATEMENT:
    Within Geometric Complexity Theory, "occurrence obstructions" — proving
    lower bounds by exhibiting a GL_n-representation that occurs in one orbit
    closure but not another — cannot prove perm ≠ det.
    (Bürgisser-Ikenmeyer-Panova 2016.)
-/

import Barriers.Basic

namespace Barriers.B06

/-- An irreducible representation of GL_n. We treat the type as Unit
    since we only need to talk about the *existence* of obstructions. -/
def Irrep : Type := Unit

/-- A polynomial in some indeterminates — placeholder type. -/
def Poly : Type := Unit

/-- "π occurs in the coordinate ring of the orbit closure of P". -/
axiom OccursInOrbitClosure : Irrep → Poly → Prop

/-- The polynomials we care about. -/
axiom perm : Nat → Poly
axiom det : Nat → Poly

/-- An "occurrence obstruction" for separating perm_m from det_n is an
    irrep that occurs in perm_m's orbit closure but not det_n's. -/
def OccurrenceObstruction (m n : Nat) : Prop :=
  ∃ π : Irrep, OccursInOrbitClosure π (perm m) ∧ ¬ OccursInOrbitClosure π (det n)

/-- Bürgisser-Ikenmeyer-Panova 2016 (axiomatic form):
    For every m and for n = poly(m) (the parameters relevant to VP ≠ VNP),
    occurrence obstructions do not exist. -/
axiom no_occurrence_obstructions :
  ∀ m : Nat, ∀ n : Nat, n ≥ m^2 → ¬ OccurrenceObstruction m n

/-- The barrier: any proof of VP ≠ VNP via occurrence obstructions is impossible. -/
theorem occurrence_obstruction_barrier
    (m n : Nat) (h : n ≥ m^2) :
    ¬ OccurrenceObstruction m n :=
  no_occurrence_obstructions m n h

end Barriers.B06
