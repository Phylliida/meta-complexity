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

/-
  BRIDGE: BoolFn-level "concat" and the analog of concat_ge_left.

  We work at the BoolFn level (not the List Bool level) to avoid bit-encoding
  details. The concat operation at this level: given f, g : BoolFn and a
  selector index n, build the function that returns f when input n is false,
  and g when input n is true.

  This is the concrete content of B14's `concat` axiom.
-/

/-- f is "input-n-independent" if its value doesn't depend on the n-th input. -/
def isInputIndependent (f : BoolFn) (n : Nat) : Prop :=
  ∀ x b, f (fun i => if i = n then b else x i) = f x

/-- The BoolFn-level concatenation: selector-based combination of two
    functions. concatBF n f g returns g when input n is true, f when false. -/
def concatBF (n : Nat) (f g : BoolFn) : BoolFn :=
  fun x => if x n then g x else f x

/-- KEY BRIDGE LEMMA: restricting concatBF at the selector to false recovers f,
    provided f doesn't depend on the selector input. -/
theorem concatBF_restrict_left (n : Nat) (f g : BoolFn) (hf : isInputIndependent f n) :
    (fun x => (concatBF n f g) (fun i => if i = n then false else x i)) = f := by
  funext x
  show (concatBF n f g) (fun i => if i = n then false else x i) = f x
  unfold concatBF
  have h : (fun i => if i = n then false else x i) n = false := by simp
  rw [h]
  exact hf x false

/-- Symmetric: restricting concatBF at the selector to true recovers g. -/
theorem concatBF_restrict_right (n : Nat) (f g : BoolFn) (hg : isInputIndependent g n) :
    (fun x => (concatBF n f g) (fun i => if i = n then true else x i)) = g := by
  funext x
  show (concatBF n f g) (fun i => if i = n then true else x i) = g x
  unfold concatBF
  have h : (fun i => if i = n then true else x i) n = true := by simp
  rw [h]
  exact hg x true

/-- MAIN BRIDGE THEOREM: The BoolFn analog of `concat_ge_left`.

    If concatBF n f g is computable in size s, then f is also computable
    in size s. (Provided f doesn't depend on the selector input n.)

    This is the concrete content of `concat_ge_left` in B14_JointVsMin. -/
theorem concat_computability_ge_left
    (n : Nat) (f g : BoolFn) (hf : isInputIndependent f n) (s : Nat) :
    computableInSize (concatBF n f g) s → computableInSize f s := by
  rintro ⟨c, hSize, hComputes⟩
  -- Restrict c at input n to false; it has size ≤ s (by restrict_size_le).
  refine ⟨c.restrict n false, ?_, ?_⟩
  · exact Nat.le_trans (Circuit.restrict_size_le c n false) hSize
  · -- It computes f, because:
    -- (restricted c) x = c (x with n=false) = (concatBF n f g) (x with n=false) = f x
    intro x
    rw [Circuit.restrict_eval]
    have := hComputes (fun i => if i = n then false else x i)
    rw [this]
    -- Now goal: concatBF n f g (fun i => if i = n then false else x i) = f x
    -- This is exactly concatBF_restrict_left applied pointwise.
    have heq := concatBF_restrict_left n f g hf
    exact congrFun heq x

/-- Symmetric: the BoolFn analog of `concat_ge_right`. -/
theorem concat_computability_ge_right
    (n : Nat) (f g : BoolFn) (hg : isInputIndependent g n) (s : Nat) :
    computableInSize (concatBF n f g) s → computableInSize g s := by
  rintro ⟨c, hSize, hComputes⟩
  refine ⟨c.restrict n true, ?_, ?_⟩
  · exact Nat.le_trans (Circuit.restrict_size_le c n true) hSize
  · intro x
    rw [Circuit.restrict_eval]
    have := hComputes (fun i => if i = n then true else x i)
    rw [this]
    have heq := concatBF_restrict_right n f g hg
    exact congrFun heq x

/-
  CONSTRUCTIVE EXISTENCE: build a circuit computing any
  finite-arity table-lookup function. This eliminates the need to
  axiomatize "exists a circuit for any truth table."
-/

/-- Build a circuit computing the function `fun x => T (encodeBitsNat n x)`,
    where T : Nat → Bool is a table lookup and encodeBitsNat encodes the
    first n bits of x. This is recursive on n. -/
def buildCircuit (n : Nat) (T : Nat → Bool) : Circuit :=
  match n with
  | 0 => .const (T 0)
  | n+1 => Circuit.mux (.input n)
            (buildCircuit n T)              -- x n = false: use T as-is
            (buildCircuit n (fun i => T (i + 2^n)))  -- x n = true: shift T

/-- Bit-encoding for a function: sum the first n bits of x as binary. -/
def encodeBitsNat : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, x => encodeBitsNat n x + (if x n then 2^n else 0)

/-- buildCircuit n T correctly computes the function (fun x => T (encodeBitsNat n x)). -/
theorem buildCircuit_computes : ∀ (n : Nat) (T : Nat → Bool),
    (buildCircuit n T).computes (fun x => T (encodeBitsNat n x)) := by
  intro n
  induction n with
  | zero =>
    intro T x
    simp [buildCircuit, Circuit.eval, encodeBitsNat]
  | succ k ih =>
    intro T x
    show (buildCircuit (k+1) T).eval x = T (encodeBitsNat (k+1) x)
    simp [buildCircuit]
    rw [Circuit.mux_eval]
    show (if (Circuit.input k).eval x then
           (buildCircuit k (fun i => T (i + 2^k))).eval x
         else (buildCircuit k T).eval x) = T (encodeBitsNat (k+1) x)
    simp [Circuit.eval, encodeBitsNat]
    by_cases h : x k
    · simp [h]
      have := ih (fun i => T (i + 2^k)) x
      -- this : (buildCircuit k (fun i => T (i + 2^k))).eval x = T (encodeBitsNat k x + 2^k)
      exact this
    · simp [h]
      exact ih T x

/-- CONSEQUENCE: for every function `fun x => T (encodeBitsNat n x)`,
    there exists a circuit computing it (no axiom needed). -/
theorem exists_circuit_for_table (n : Nat) (T : Nat → Bool) :
    ∃ c : Circuit, c.computes (fun x => T (encodeBitsNat n x)) :=
  ⟨buildCircuit n T, buildCircuit_computes n T⟩

end Barriers.B14.Circuits
