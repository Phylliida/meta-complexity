/-
  Cardinality-based proof of exists_high_complexity_TT.

  STATUS: partial attempt. The full proof requires:
  1. Bounding the cardinality of "small-circuit-computable" functions
     of fixed arity
  2. Comparing to 2^(2^n) (total arity-n functions)
  3. Pigeonhole

  This file lays the groundwork.
-/

import Barriers.B14_CircuitModel
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

namespace Barriers.B14.Counting

open Barriers.B14.Circuits

/-- A Boolean function of arity n (taking n bits and returning a bit). -/
abbrev ArityN (n : Nat) : Type := (Fin n → Bool) → Bool

/-- ArityN n is finite. Inferred from Fintype on function space. -/
instance (n : Nat) : Fintype (ArityN n) := inferInstance

/-- Cardinality of ArityN n is 2^(2^n).
    This is the BASIC counting fact for Boolean functions. -/
theorem ArityN_card (n : Nat) : Fintype.card (ArityN n) = 2 ^ (2 ^ n) := by
  simp [ArityN, Fintype.card_fin, Fintype.card_bool]

/-- The set of arity-n functions computable by a circuit of size ≤ s. -/
def ComputableArityN (n s : Nat) : Set (ArityN n) :=
  { f | ∃ c : Circuit, c.size ≤ s ∧ ∀ x : Fin n → Bool,
        c.eval (fun i => if h : i < n then x ⟨i, h⟩ else false) = f x }

-- KEY GOAL (not yet proven): For each (n, s) there are FINITELY many circuits
-- of size ≤ s using inputs < n, so the set of arity-n functions they
-- compute is also finite.
-- TODO: Prove ComputableArityN n s is finite with explicit bound.

-- The bound we ultimately want:
-- For each (n, s) with 2^(2^n) > (some_bound depending on s),
-- ∃ f : ArityN n with f ∉ ComputableArityN n s.
-- Translation to TruthTable: ∃ T at arity n with CircuitSize T > s.
-- TODO: Prove this and connect to exists_high_complexity_TT.

end Barriers.B14.Counting
