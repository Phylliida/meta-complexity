/-
  Concrete Boolean circuit model — a stepping stone toward replacing
  abstract `CircuitSize` axioms with concrete theorems.

  This module is independent of B14_JointVsMin: it builds up basic
  Boolean circuit machinery. Future work can connect this to B14's
  abstract framework (defining a concrete CircuitSize and proving the
  concat properties as theorems).
-/

namespace Barriers.B14.Circuits

/-- A Boolean circuit: tree-structured with const/input/not/and/or gates.
    Inputs are indexed by natural numbers. -/
inductive Circuit : Type
  | const : Bool → Circuit
  | input : Nat → Circuit
  | not : Circuit → Circuit
  | and : Circuit → Circuit → Circuit
  | or : Circuit → Circuit → Circuit
deriving DecidableEq, Repr

/-- Size of a circuit: number of gates including inputs and constants. -/
def Circuit.size : Circuit → Nat
  | .const _ => 1
  | .input _ => 1
  | .not c => c.size + 1
  | .and c d => c.size + d.size + 1
  | .or c d => c.size + d.size + 1

/-- Evaluate a circuit on an input assignment. -/
def Circuit.eval : Circuit → (Nat → Bool) → Bool
  | .const b, _ => b
  | .input i, x => x i
  | .not c, x => ! (c.eval x)
  | .and c d, x => c.eval x && d.eval x
  | .or c d, x => c.eval x || d.eval x

/-- Circuit c computes function f if they agree on all assignments. -/
def Circuit.computes (c : Circuit) (f : (Nat → Bool) → Bool) : Prop :=
  ∀ x, c.eval x = f x

/-- A circuit's size is always at least 1. -/
theorem Circuit.size_pos (c : Circuit) : 1 ≤ c.size := by
  cases c <;> simp [Circuit.size] <;> omega

/-- Constants have size 1. -/
theorem Circuit.const_size (b : Bool) : (Circuit.const b).size = 1 := rfl

/-- Inputs have size 1. -/
theorem Circuit.input_size (i : Nat) : (Circuit.input i).size = 1 := rfl

/-- Constants compute the constant function. -/
theorem Circuit.const_computes (b : Bool) :
    (Circuit.const b).computes (fun _ => b) := by
  intro x; rfl

/-- A circuit can be restricted: substitute a constant for an input variable.
    The resulting circuit has size ≤ original size. -/
def Circuit.restrict : Circuit → Nat → Bool → Circuit
  | .const b, _, _ => .const b
  | .input i, j, b => if i = j then .const b else .input i
  | .not c, j, b => .not (c.restrict j b)
  | .and c d, j, b => .and (c.restrict j b) (d.restrict j b)
  | .or c d, j, b => .or (c.restrict j b) (d.restrict j b)

/-- Restriction preserves or decreases size. -/
theorem Circuit.restrict_size_le (c : Circuit) (j : Nat) (b : Bool) :
    (c.restrict j b).size ≤ c.size := by
  induction c with
  | const _ => simp [Circuit.restrict, Circuit.size]
  | input i =>
    simp [Circuit.restrict, Circuit.size]
    by_cases h : i = j
    · simp [h, Circuit.size]
    · simp [h, Circuit.size]
  | not c ih => simp [Circuit.restrict, Circuit.size]; omega
  | and c d ihc ihd => simp [Circuit.restrict, Circuit.size]; omega
  | or c d ihc ihd => simp [Circuit.restrict, Circuit.size]; omega

/-- Restriction correctly evaluates the restricted function. -/
theorem Circuit.restrict_eval (c : Circuit) (j : Nat) (b : Bool) (x : Nat → Bool) :
    (c.restrict j b).eval x = c.eval (fun i => if i = j then b else x i) := by
  induction c with
  | const _ => rfl
  | input i =>
    simp [Circuit.restrict, Circuit.eval]
    by_cases h : i = j
    · simp [h, Circuit.eval]
    · simp [h, Circuit.eval]
  | not c ih => simp [Circuit.restrict, Circuit.eval, ih]
  | and c d ihc ihd => simp [Circuit.restrict, Circuit.eval, ihc, ihd]
  | or c d ihc ihd => simp [Circuit.restrict, Circuit.eval, ihc, ihd]

/-- Multiplexer: build a circuit that selects between two inputs based on a
    selector. mux(s, c, d) = if s then d else c. -/
def Circuit.mux (s c d : Circuit) : Circuit :=
  .or (.and (.not s) c) (.and s d)

/-- Multiplexer size bound: bounded by 2·size(s) + size(c) + size(d) + O(1). -/
theorem Circuit.mux_size_le (s c d : Circuit) :
    (Circuit.mux s c d).size ≤ 2 * s.size + c.size + d.size + 4 := by
  simp [Circuit.mux, Circuit.size]
  omega

/-- Multiplexer evaluates correctly. -/
theorem Circuit.mux_eval (s c d : Circuit) (x : Nat → Bool) :
    (Circuit.mux s c d).eval x = if s.eval x then d.eval x else c.eval x := by
  simp [Circuit.mux, Circuit.eval]
  by_cases h : s.eval x = true
  · simp [h]
  · simp [Bool.not_eq_true] at h; simp [h]

/-
  CIRCUIT-SIZE ABSTRACTION

  Define `CSize f` as the minimum circuit size needed to compute function f.
  This is the *concrete model* for the abstract CircuitSize in B14_JointVsMin.
-/

/-- A function on Booleans (with variable indices in Nat). -/
abbrev BoolFn := (Nat → Bool) → Bool

/-- "Some circuit of size ≤ s computes f." -/
def computableInSize (f : BoolFn) (s : Nat) : Prop :=
  ∃ c : Circuit, c.size ≤ s ∧ c.computes f

/-- The KEY THEOREM: restriction preserves computability with same size bound.

    If f is computable in size s, then restricting f's j-th input to b
    gives a function also computable in size ≤ s.

    This is the *concrete content* of the "concat_ge" axioms in B14.

    In terms of CircuitSize: CircuitSize(f restricted at j to b) ≤ CircuitSize(f). -/
theorem restrict_preserves_size (f : BoolFn) (s : Nat) (j : Nat) (b : Bool) :
    computableInSize f s →
    computableInSize (fun x => f (fun i => if i = j then b else x i)) s := by
  rintro ⟨c, hSize, hComputes⟩
  refine ⟨c.restrict j b, ?_, ?_⟩
  · exact Nat.le_trans (Circuit.restrict_size_le c j b) hSize
  · intro x
    rw [Circuit.restrict_eval]
    exact hComputes _

/-- The concrete circuit-size lower bound: if "restricted f" has size > s,
    then so does the original f.

    This is exactly the contrapositive of restrict_preserves_size, and
    is the concrete content of concat_ge_left/right in the abstract framework. -/
theorem original_has_size_ge_restricted (f : BoolFn) (s : Nat) (j : Nat) (b : Bool) :
    ¬ computableInSize (fun x => f (fun i => if i = j then b else x i)) s →
    ¬ computableInSize f s := by
  intro h hf
  exact h (restrict_preserves_size f s j b hf)

/-- For every k ≥ 1, there exists a circuit of size exactly k. -/
theorem Circuit.exists_of_size : ∀ k : Nat, 1 ≤ k → ∃ c : Circuit, c.size = k := by
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : 1 ≤ n
    · obtain ⟨c, hc⟩ := ih hn
      refine ⟨.not c, ?_⟩
      simp [Circuit.size, hc]
    · -- n = 0, so k = 1
      have hn0 : n = 0 := by omega
      refine ⟨.const true, ?_⟩
      simp [Circuit.size]
      omega

/-- For every k ≥ 1, there exists *some* function f and a circuit of size k
    computing it. (Existence of circuits of arbitrary size — concrete
    content of "exists_truth_table_of_complexity" in B14.) -/
theorem exists_circuit_and_function_of_size (k : Nat) (hk : 1 ≤ k) :
    ∃ (c : Circuit) (f : BoolFn), c.size = k ∧ c.computes f := by
  obtain ⟨c, hsize⟩ := Circuit.exists_of_size k hk
  refine ⟨c, c.eval, hsize, ?_⟩
  intro x; rfl

end Barriers.B14.Circuits
