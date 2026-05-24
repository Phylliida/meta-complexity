/-
  Proving exists_high_complexity_TT via parity.

  PARITY of n bits requires CircuitSize ≥ n: any circuit computing parity
  must read all n inputs, and our tree-style circuits have one leaf per
  input usage, giving size ≥ number of distinct inputs.

  This gives a CONSTRUCTIVE witness for arbitrary high CircuitSize.
-/

import Barriers.B14_CircuitModel
import Mathlib.Data.Finset.Card

namespace Barriers.B14.Circuits

/-- The set of input indices a circuit uses. -/
def Circuit.inputsUsed : Circuit → Finset Nat
  | .const _ => ∅
  | .input i => {i}
  | .not c => c.inputsUsed
  | .and c d => c.inputsUsed ∪ d.inputsUsed
  | .or c d => c.inputsUsed ∪ d.inputsUsed

/-- A circuit's size is at least its number of distinct inputs used.
    (Trees have one leaf per input occurrence; distinct inputs need
    distinct leaves.) -/
theorem Circuit.size_ge_inputs (c : Circuit) :
    c.inputsUsed.card ≤ c.size := by
  induction c with
  | const _ => simp [Circuit.inputsUsed, Circuit.size]
  | input i => simp [Circuit.inputsUsed, Circuit.size]
  | not c ih => simp [Circuit.inputsUsed, Circuit.size]; omega
  | and c d ihc ihd =>
    simp [Circuit.inputsUsed, Circuit.size]
    calc (c.inputsUsed ∪ d.inputsUsed).card
        ≤ c.inputsUsed.card + d.inputsUsed.card := Finset.card_union_le _ _
      _ ≤ c.size + d.size := by omega
      _ ≤ c.size + d.size + 1 := by omega
  | or c d ihc ihd =>
    simp [Circuit.inputsUsed, Circuit.size]
    calc (c.inputsUsed ∪ d.inputsUsed).card
        ≤ c.inputsUsed.card + d.inputsUsed.card := Finset.card_union_le _ _
      _ ≤ c.size + d.size := by omega
      _ ≤ c.size + d.size + 1 := by omega

/-- If a circuit doesn't use input i, its evaluation doesn't depend on x i. -/
theorem Circuit.eval_indep_of_unused (c : Circuit) (i : Nat) (h : i ∉ c.inputsUsed)
    (x : Nat → Bool) (b : Bool) :
    c.eval x = c.eval (fun j => if j = i then b else x j) := by
  induction c with
  | const v =>
    simp [Circuit.eval]
  | input j =>
    simp [Circuit.inputsUsed] at h
    simp [Circuit.eval]
    -- h : ¬ i = j, so j ≠ i
    have hji : j ≠ i := fun hji => h hji.symm
    simp [hji]
  | not c ih =>
    simp [Circuit.inputsUsed] at h
    simp [Circuit.eval]
    exact ih h
  | and c d ihc ihd =>
    simp [Circuit.inputsUsed] at h
    obtain ⟨h1, h2⟩ := h
    simp [Circuit.eval, ihc h1, ihd h2]
  | or c d ihc ihd =>
    simp [Circuit.inputsUsed] at h
    obtain ⟨h1, h2⟩ := h
    simp [Circuit.eval, ihc h1, ihd h2]

/-- Parity over inputs 0..n-1, defined recursively for clean induction. -/
def parityFn : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n+1, x => xor (x n) (parityFn n x)

/-- Lemma: bits ≥ n don't affect parityFn n. -/
theorem parityFn_indep_high (n : Nat) (x : Nat → Bool) (j : Nat) (hj : n ≤ j) (b : Bool) :
    parityFn n x = parityFn n (fun i => if i = j then b else x i) := by
  induction n with
  | zero => simp [parityFn]
  | succ k ih =>
    simp [parityFn]
    have hk : k ≤ j := Nat.le_of_succ_le hj
    have hkne : k ≠ j := Nat.ne_of_lt hj
    rw [← ih hk]
    simp [hkne]

/-- LEMMA: flipping bit i (for i < n) flips parityFn n. -/
theorem parityFn_flip (n i : Nat) (hi : i < n) (x : Nat → Bool) :
    parityFn n (fun j => if j = i then !x i else x j) = !(parityFn n x) := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp [parityFn]
    by_cases hik : i = k
    · -- i = k: flipping the top bit
      subst hik
      simp
      have h_low : parityFn i (fun j => if j = i then !x i else x j) = parityFn i x :=
        (parityFn_indep_high i x i (Nat.le_refl i) (!x i)).symm
      rw [h_low]
    · -- i < k: by IH
      have hik' : i < k := by omega
      have hik_ne : k ≠ i := by omega
      simp [hik_ne]
      have := ih hik'
      rw [this]
      cases x k <;> cases parityFn k x <;> simp

/-- THEOREM: any circuit computing parityFn n must use all inputs 0..n-1. -/
theorem parityFn_uses_all_inputs (n : Nat) (c : Circuit)
    (h : ∀ x, c.eval x = parityFn n x) (i : Nat) (hi : i < n) :
    i ∈ c.inputsUsed := by
  by_contra hni
  let x : Nat → Bool := fun _ => false
  let x' : Nat → Bool := fun j => if j = i then !x i else x j
  have h_eq : c.eval x = c.eval x' :=
    Circuit.eval_indep_of_unused c i hni x (!x i)
  have h_flip := parityFn_flip n i hi x
  have hx : c.eval x = parityFn n x := h x
  have hx' : c.eval x' = parityFn n x' := h x'
  rw [h_flip] at hx'
  rw [hx, hx'] at h_eq
  cases parityFn n x <;> simp at h_eq

/-- THE KEY RESULT: any circuit computing parity n has size ≥ n.

    Proof: by parityFn_uses_all_inputs, the circuit's inputsUsed ⊇ {0..n-1}.
    Hence |inputsUsed| ≥ n. By size_ge_inputs, c.size ≥ |inputsUsed| ≥ n. -/
theorem parityFn_circuit_size (n : Nat) (c : Circuit) (h : ∀ x, c.eval x = parityFn n x) :
    n ≤ c.size := by
  have h_all : ∀ i, i < n → i ∈ c.inputsUsed := parityFn_uses_all_inputs n c h
  have h_subset : Finset.range n ⊆ c.inputsUsed := by
    intro i hi
    simp at hi
    exact h_all i hi
  have h_card : n ≤ c.inputsUsed.card := by
    calc n = (Finset.range n).card := by rw [Finset.card_range]
      _ ≤ c.inputsUsed.card := Finset.card_le_card h_subset
  exact Nat.le_trans h_card (Circuit.size_ge_inputs c)

/-- COROLLARY: any function f equal to parityFn n on appropriate inputs requires
    a circuit of size ≥ n. We can also relax to BoolFn agreeing only on a
    specific subset. -/
theorem parityFn_computableInSize_ge (n s : Nat) (h : computableInSize (parityFn n) s) :
    n ≤ s := by
  obtain ⟨c, hcsize, hcompute⟩ := h
  exact Nat.le_trans (parityFn_circuit_size n c hcompute) hcsize

end Barriers.B14.Circuits
