/-
  BRIDGE: connect the abstract framework to the concrete circuit model
  using a clean type `ConcreteTT n := Fin (2^n) → Bool` instead of
  `List Bool`. This avoids the list-manipulation lemmas that aren't
  available without mathlib.

  The result: a fully-proven bridge at the BoolFn level, showing how
  truth-table concatenation corresponds to selector-based combination
  of Boolean functions.
-/

import Barriers.B14_CircuitModel

namespace Barriers.B14.Bridge

open Barriers.B14.Circuits

/-- Encode an n-bit Boolean assignment as a natural number index. -/
def encodeBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, x => encodeBits n x + (if x n then 2^n else 0)

theorem encodeBits_succ (n : Nat) (x : Nat → Bool) :
    encodeBits (n+1) x = encodeBits n x + (if x n then 2^n else 0) := rfl

/-- The bit-encoding is bounded: encodeBits n x < 2^n. -/
theorem encodeBits_lt (n : Nat) (x : Nat → Bool) : encodeBits n x < 2^n := by
  induction n with
  | zero => simp [encodeBits]
  | succ k ih =>
    rw [encodeBits_succ, Nat.pow_succ]
    by_cases h : x k
    · simp [h]; omega
    · simp [h]
      have : 2^k ≤ 2^k * 2 := by omega
      omega

/-- Helper: encodeBits k ignores inputs at indices ≥ k. -/
theorem encodeBits_ignore_high (k j : Nat) (x : Nat → Bool) (b : Bool) :
    k ≤ j → encodeBits k (fun i => if i = j then b else x i) = encodeBits k x := by
  induction k with
  | zero => intro _; simp [encodeBits]
  | succ m ih =>
    intro h
    have hm : m ≤ j := by omega
    rw [encodeBits_succ, encodeBits_succ]
    rw [ih hm]
    have hmne : m ≠ j := by omega
    simp [hmne]

/-- A concrete truth table: a function from Nat to Bool. The arity n is
    a separate parameter; only indices < 2^n carry meaningful values. -/
def ConcreteTT : Type := Nat → Bool

/-- Interpret a concrete TT as a BoolFn (given its arity n). -/
def ConcreteTT.toBoolFn (n : Nat) (T : ConcreteTT) : BoolFn :=
  fun x => T (encodeBits n x)

/-- Concatenate two concrete TTs of arity n into one of arity n+1. -/
def ConcreteTT.append (n : Nat) (T1 T2 : ConcreteTT) : ConcreteTT :=
  fun i => if i < 2^n then T1 i else T2 (i - 2^n)

/-- KEY BRIDGE THEOREM: toBoolFn of an appended TT = concatBF of toBoolFns. -/
theorem ConcreteTT.toBoolFn_append (n : Nat) (T1 T2 : ConcreteTT) :
    (ConcreteTT.append n T1 T2).toBoolFn (n+1) = concatBF n (T1.toBoolFn n) (T2.toBoolFn n) := by
  funext x
  unfold ConcreteTT.toBoolFn ConcreteTT.append concatBF
  rw [encodeBits_succ]
  by_cases hxn : x n
  · -- x n = true: take T2 branch
    have h_idx_ge : ¬ (encodeBits n x + 2^n < 2^n) := by
      have := encodeBits_lt n x; omega
    simp [hxn, h_idx_ge]
  · -- x n = false: take T1 branch
    have h_idx_lt : encodeBits n x < 2^n := encodeBits_lt n x
    simp [hxn, h_idx_lt]

/-- toBoolFn at arity n is input-n-independent. -/
theorem ConcreteTT.toBoolFn_input_independent (n : Nat) (T : ConcreteTT) :
    isInputIndependent (T.toBoolFn n) n := by
  intro x b
  unfold ConcreteTT.toBoolFn
  congr 1
  exact encodeBits_ignore_high n n x b (Nat.le_refl n)

/-
  THE FULL BRIDGE THEOREM: structural concat-ge property at the
  ConcreteTT level, derived from the circuit model.

  Defines a "circuit size" function on ConcreteTT (via toBoolFn and
  computableInSize), then proves concat_ge_left as a real theorem.
-/

/-- A ConcreteTT (with arity n) is computable in size s if there's a
    circuit of size ≤ s computing its associated BoolFn. -/
def ConcreteTT.computableInSize (n : Nat) (T : ConcreteTT) (s : Nat) : Prop :=
  Barriers.B14.Circuits.computableInSize (T.toBoolFn n) s

/-- MAIN THEOREM: appending preserves computability of T1.
    If `append n T1 T2` (arity n+1) has a circuit of size ≤ s,
    then so does T1 (at arity n).

    This is `concat_ge_left` in B14_JointVsMin — but PROVEN. -/
theorem ConcreteTT.append_computable_ge_left
    (n : Nat) (T1 T2 : ConcreteTT) (s : Nat) :
    (ConcreteTT.append n T1 T2).computableInSize (n+1) s →
    T1.computableInSize n s := by
  intro h
  unfold ConcreteTT.computableInSize at h ⊢
  rw [ConcreteTT.toBoolFn_append] at h
  exact concat_computability_ge_left n (T1.toBoolFn n) (T2.toBoolFn n)
    (ConcreteTT.toBoolFn_input_independent n T1) s h

/-- Symmetric. -/
theorem ConcreteTT.append_computable_ge_right
    (n : Nat) (T1 T2 : ConcreteTT) (s : Nat) :
    (ConcreteTT.append n T1 T2).computableInSize (n+1) s →
    T2.computableInSize n s := by
  intro h
  unfold ConcreteTT.computableInSize at h ⊢
  rw [ConcreteTT.toBoolFn_append] at h
  exact concat_computability_ge_right n (T1.toBoolFn n) (T2.toBoolFn n)
    (ConcreteTT.toBoolFn_input_independent n T2) s h

end Barriers.B14.Bridge
