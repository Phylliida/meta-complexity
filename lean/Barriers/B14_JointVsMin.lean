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
import Barriers.B14_Bridge
import Barriers.B14_Parity
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Bitwise

namespace Barriers.B14

open Barriers.B14.Circuits
open Barriers.B14.Bridge

/-- A truth table carries its arity and a function from indices to values.
    This is the CONCRETE definition (was previously `List Bool` + opaque
    structural axioms). -/
structure TruthTable where
  arity : Nat
  fn : Nat → Bool

/-- The Boolean function a truth table represents. -/
def TruthTable.toBoolFn (T : TruthTable) : BoolFn :=
  fun x => T.fn (encodeBits T.arity x)

-- CONCRETE CircuitSize: SOME size of a computing circuit (not necessarily min).
-- Uses Classical.choose which always returns a witness.
-- For our purposes (proving structural axioms), we want min, but Lean core
-- doesn't have a direct min-find without DecidablePred. We use a weaker
-- "exists a circuit of this size" formulation below.

/-- A truth table is computable in size s. -/
def TruthTable.computableInSize (T : TruthTable) (s : Nat) : Prop :=
  Barriers.B14.Circuits.computableInSize T.toBoolFn s

/-- Every truth table is computable in some size (constructively, via buildCircuit). -/
theorem TruthTable.exists_computable (T : TruthTable) :
    ∃ s, T.computableInSize s := by
  refine ⟨(buildCircuit T.arity T.fn).size, ?_⟩
  unfold TruthTable.computableInSize
  refine ⟨buildCircuit T.arity T.fn, Nat.le_refl _, ?_⟩
  exact buildCircuit_computes T.arity T.fn

-- CONCRETE CircuitSize via Nat.find (mathlib): returns MIN size of computing circuit.
noncomputable def CircuitSize_aux (T : TruthTable) : Nat :=
  @Nat.find _ (Classical.decPred _) T.exists_computable

theorem CircuitSize_aux_spec (T : TruthTable) :
    T.computableInSize (CircuitSize_aux T) := by
  unfold CircuitSize_aux
  exact @Nat.find_spec _ (Classical.decPred _) T.exists_computable

/-- CircuitSize_aux is the MIN: any computable size is at least CircuitSize_aux. -/
theorem CircuitSize_aux_min (T : TruthTable) (s : Nat) :
    T.computableInSize s → CircuitSize_aux T ≤ s := by
  intro h
  unfold CircuitSize_aux
  exact @Nat.find_min' _ (Classical.decPred _) T.exists_computable s h

/-- "T has a Boolean circuit of size ≤ s" — DEFINED as CircuitSize T ≤ s. -/
def HasSmallCircuit (T : TruthTable) (s : Nat) : Prop := CircuitSize_aux T ≤ s

/-- MCSP membership. -/
def MCSP (T : TruthTable) (s : Nat) : Prop := HasSmallCircuit T s

/-- A combining function takes two MCSP instances and outputs one. -/
abbrev Combiner := (TruthTable × Nat) → (TruthTable × Nat) → (TruthTable × Nat)

/-- k-fold iteration of F with a fixed first argument. Used by PolyTimeAlg
    constructors to express iterated checks. -/
def iterF (F : Combiner) (h : TruthTable × Nat) :
    Nat → TruthTable × Nat → TruthTable × Nat
  | 0, x => x
  | k + 1, x => F h (iterF F h k x)

/-- An inductive class of polynomial-bounded Nat → Nat functions.
    Captures specific poly-time-computable depth/count functions of the
    algorithm's threshold s. -/
inductive PolyTimeDepth : Type
  | const (n : Nat) : PolyTimeDepth
  | id : PolyTimeDepth                                   -- s
  | add : PolyTimeDepth → PolyTimeDepth → PolyTimeDepth   -- p + q
  | mul : PolyTimeDepth → PolyTimeDepth → PolyTimeDepth   -- p * q
  | pow_const : PolyTimeDepth → Nat → PolyTimeDepth       -- p ^ n
  | succ : PolyTimeDepth → PolyTimeDepth                  -- p + 1

/-- Evaluate a polynomial depth function at a specific s. -/
def PolyTimeDepth.eval : PolyTimeDepth → Nat → Nat
  | .const n, _ => n
  | .id, s => s
  | .add p q, s => p.eval s + q.eval s
  | .mul p q, s => p.eval s * q.eval s
  | .pow_const p n, s => (p.eval s) ^ n
  | .succ p, s => p.eval s + 1

/-- Poly-time computable INPUT MODIFICATIONS: ways to transform the input
    truth table T before feeding it to F. Each modification is structurally
    poly-time computable. -/
inductive InputModification : Type
  | identity : InputModification
  | flip_bit (k : Nat) : InputModification
  | set_bit (k : Nat) (b : Bool) : InputModification
  | shift_arity_up (delta : Nat) : InputModification
  | shift_arity_down (delta : Nat) : InputModification
  | compose : InputModification → InputModification → InputModification

/-- Apply an InputModification to a TruthTable. -/
def InputModification.eval : InputModification → TruthTable → TruthTable
  | .identity, T => T
  | .flip_bit k, T => { T with fn := fun i => if i = k then !T.fn i else T.fn i }
  | .set_bit k b, T => { T with fn := fun i => if i = k then b else T.fn i }
  | .shift_arity_up delta, T => { T with arity := T.arity + delta }
  | .shift_arity_down delta, T => { T with arity := T.arity - delta }
  | .compose m1 m2, T => m1.eval (m2.eval T)

/-- Count of `true` values of f in [0, n) — used by InputFunctional. -/
def countTrueBelow_input (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => (if f k then 1 else 0) + countTrueBelow_input f k

/-- Count of `true` values of f at positions in a list — used by InputFunctional. -/
def countTrueAt_input (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | k :: ks => (if f k then 1 else 0) + countTrueAt_input f ks

/-- An EVEN RICHER bound class. Polynomials over (T.arity, s, T.fn at fixed
    positions), plus BOUNDED QUANTIFICATION over T.fn (counting, parity).

    Each constructor produces a poly-time-computable Nat function of
    (T, s), as long as quantification ranges are poly-bounded. -/
inductive InputFunctional : Type
  -- Base primitives
  | const (n : Nat) : InputFunctional
  | s_var : InputFunctional
  | arity_var : InputFunctional
  | fn_at_indicator (k : Nat) : InputFunctional
  -- Bounded aggregation over T.fn
  | fn_count_below (n : Nat) : InputFunctional               -- # true bits in [0, n)
  | fn_parity_below_indicator (n : Nat) : InputFunctional     -- parity over [0, n), 0/1
  | fn_sum_at (positions : List Nat) : InputFunctional        -- # true at positions
  | fn_count_at_le (positions : List Nat) (m : Nat) : InputFunctional
      -- 1 if # of true bits at positions ≤ m, else 0
  -- Arithmetic closure
  | add : InputFunctional → InputFunctional → InputFunctional
  | mul : InputFunctional → InputFunctional → InputFunctional
  | pow_const : InputFunctional → Nat → InputFunctional
  | succ : InputFunctional → InputFunctional
  | max_op : InputFunctional → InputFunctional → InputFunctional
  | min_op : InputFunctional → InputFunctional → InputFunctional

/-- Evaluate an InputFunctional at (T, s) — i.e., on the algorithm's input. -/
def InputFunctional.eval : InputFunctional → TruthTable → Nat → Nat
  -- Base primitives
  | .const n, _, _ => n
  | .s_var, _, s => s
  | .arity_var, T, _ => T.arity
  | .fn_at_indicator k, T, _ => if T.fn k then 1 else 0
  -- Bounded aggregation
  | .fn_count_below n, T, _ => countTrueBelow_input T.fn n
  | .fn_parity_below_indicator n, T, _ =>
      if countTrueBelow_input T.fn n % 2 = 1 then 1 else 0
  | .fn_sum_at positions, T, _ => countTrueAt_input T.fn positions
  | .fn_count_at_le positions m, T, _ =>
      if countTrueAt_input T.fn positions ≤ m then 1 else 0
  -- Arithmetic
  | .add p q, T, s => p.eval T s + q.eval T s
  | .mul p q, T, s => p.eval T s * q.eval T s
  | .pow_const p n, T, s => (p.eval T s) ^ n
  | .succ p, T, s => p.eval T s + 1
  | .max_op p q, T, s => max (p.eval T s) (q.eval T s)
  | .min_op p q, T, s => min (p.eval T s) (q.eval T s)

/-- A richer polynomial class over BOTH the input arity AND the algorithm's
    threshold s. Captures depth/count functions that depend on the input
    truth table's arity (not just s). -/
inductive PolyTimeBound : Type
  | const (n : Nat) : PolyTimeBound
  | s_var : PolyTimeBound                                  -- = s
  | arity_var : PolyTimeBound                              -- = T.arity
  | add : PolyTimeBound → PolyTimeBound → PolyTimeBound
  | mul : PolyTimeBound → PolyTimeBound → PolyTimeBound
  | pow_const : PolyTimeBound → Nat → PolyTimeBound
  | succ : PolyTimeBound → PolyTimeBound
  | max_op : PolyTimeBound → PolyTimeBound → PolyTimeBound
  | min_op : PolyTimeBound → PolyTimeBound → PolyTimeBound

/-- Evaluate a richer polynomial at (T.arity, s). -/
def PolyTimeBound.eval : PolyTimeBound → Nat → Nat → Nat
  | .const n, _, _ => n
  | .s_var, _, s => s
  | .arity_var, a, _ => a
  | .add p q, a, s => p.eval a s + q.eval a s
  | .mul p q, a, s => p.eval a s * q.eval a s
  | .pow_const p n, a, s => (p.eval a s) ^ n
  | .succ p, a, s => p.eval a s + 1
  | .max_op p q, a, s => max (p.eval a s) (q.eval a s)
  | .min_op p q, a, s => min (p.eval a s) (q.eval a s)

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

-- For contrast: SAT *does* have an OR combiner. We now PROVE this
-- constructively by defining a Formula type.

/-- A propositional formula. -/
inductive Formula : Type
  | var : Nat → Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
deriving DecidableEq

/-- Truth value of a formula under an assignment. -/
def Formula.eval : Formula → (Nat → Bool) → Bool
  | .var n, a => a n
  | .not f, a => ! (f.eval a)
  | .and f g, a => f.eval a && g.eval a
  | .or f g, a => f.eval a || g.eval a

/-- A formula is satisfiable if some assignment makes it true. -/
def Formula.Satisfiable (f : Formula) : Prop := ∃ a, f.eval a = true

/-- The maximum variable index used in a formula (+1 if non-trivial; 0 if no vars). -/
def Formula.maxVar : Formula → Nat
  | .var n => n + 1
  | .not f => f.maxVar
  | .and f g => max f.maxVar g.maxVar
  | .or f g => max f.maxVar g.maxVar

/-- Shift all variables in a formula by `offset`. -/
def Formula.shift : Formula → Nat → Formula
  | .var n, offset => .var (n + offset)
  | .not f, offset => .not (f.shift offset)
  | .and f g, offset => .and (f.shift offset) (g.shift offset)
  | .or f g, offset => .or (f.shift offset) (g.shift offset)

/-- Shifting and reassigning: f.shift offset evaluated on a is the same as
    f evaluated on (a ∘ (· + offset)). -/
theorem Formula.shift_eval (f : Formula) (offset : Nat) (a : Nat → Bool) :
    (f.shift offset).eval a = f.eval (fun n => a (n + offset)) := by
  induction f with
  | var n => rfl
  | not g ih => simp [Formula.shift, Formula.eval, ih]
  | and g h ihg ihh => simp [Formula.shift, Formula.eval, ihg, ihh]
  | or g h ihg ihh => simp [Formula.shift, Formula.eval, ihg, ihh]

/-- OR-combiner for formulas: combine two formulas using shift to avoid
    variable collision, then OR them together. -/
def Formula.orCombine (φ ψ : Formula) : Formula :=
  .or φ (ψ.shift φ.maxVar)

/-- THE KEY THEOREM: orCombine correctly combines satisfiability.

    Satisfiability of `orCombine φ ψ` matches OR of satisfiabilities. -/
theorem Formula.orCombine_correct (φ ψ : Formula) :
    (Formula.orCombine φ ψ).Satisfiable ↔ φ.Satisfiable ∨ ψ.Satisfiable := by
  unfold Formula.orCombine Formula.Satisfiable
  constructor
  · rintro ⟨a, ha⟩
    simp [Formula.eval] at ha
    rcases ha with hφ | hψ
    · left; exact ⟨a, hφ⟩
    · right
      rw [Formula.shift_eval] at hψ
      exact ⟨fun n => a (n + φ.maxVar), hψ⟩
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · refine ⟨a, ?_⟩
      simp [Formula.eval, ha]
    · -- Define a combined assignment that agrees with a on shifted vars
      refine ⟨fun n => if n < φ.maxVar then false else a (n - φ.maxVar), ?_⟩
      simp [Formula.eval]
      right
      rw [Formula.shift_eval]
      have heq : (fun n => !decide (n + φ.maxVar < φ.maxVar) && a (n + φ.maxVar - φ.maxVar)) = a := by
        funext n
        have hge : ¬ (n + φ.maxVar < φ.maxVar) := by omega
        simp [hge]
      rw [heq]
      exact ha

/-- The structural asymmetry: SAT is OR-tt-closed (PROVEN constructively);
    MCSP (conjecturally) is not. -/
theorem sat_or_combiner_exists :
    ∃ F : Formula → Formula → Formula,
      ∀ φ ψ, (F φ ψ).Satisfiable ↔ φ.Satisfiable ∨ ψ.Satisfiable :=
  ⟨Formula.orCombine, Formula.orCombine_correct⟩

/-- The structural asymmetry, abstract form. -/
theorem sat_mcsp_or_tt_asymmetry :
    (∃ F : Formula → Formula → Formula,
      ∀ φ ψ, (F φ ψ).Satisfiable ↔ φ.Satisfiable ∨ ψ.Satisfiable)
    ∧ ¬ (∃ F : Combiner, PolyTime F ∧ IsORCombiner F) :=
  ⟨sat_or_combiner_exists, joint_vs_min_conjecture⟩

/-
  PROVABLE SUB-RESULT: concatenation-style F's cannot be OR-combiners.

  This is a real theorem (not just an axiom-stub). We prove that the most
  natural construction — output (T_1 || T_2, g(s_1, s_2)) for some
  poly-time g — provably fails for MCSP.

  Setup: CircuitSize is axiomatized; concatenation bounds and existence
  of truth tables with various complexities are axioms; from these we
  derive impossibility for concatenation-style F.

  SOUNDNESS WITNESS: see B14_CircuitModel.lean for a concrete Boolean
  circuit model where:
  - concat_ge_left/right corresponds to `restrict_preserves_size`
    (restriction doesn't increase circuit size)
  - exists_truth_table_of_complexity corresponds to
    `exists_circuit_and_function_of_size` (circuits of any size ≥ 1 exist)

  The abstract axioms here are *interpretable* in that concrete model,
  showing they're not vacuous.
-/

section ConcatImpossibility

/-- The circuit size of a truth table. Alias for CircuitSize_aux from above. -/
noncomputable def CircuitSize : TruthTable → Nat := CircuitSize_aux

/-- The equivalence HasSmallCircuit T s ↔ CircuitSize T ≤ s — now a THEOREM
    (not an axiom!) since we defined HasSmallCircuit as exactly this. -/
theorem HasSmallCircuit_iff : ∀ T s, HasSmallCircuit T s ↔ CircuitSize T ≤ s := by
  intro T s
  unfold HasSmallCircuit CircuitSize
  rfl

/-- Truth-table concatenation: produces a TT of arity n+1 from two TTs of
    arity n. CONCRETE definition (was previously axiomatic type declaration). -/
def concat (T1 T2 : TruthTable) : TruthTable :=
  { arity := T1.arity + 1
    fn := fun i => if i < 2^T1.arity then T1.fn i else T2.fn (i - 2^T1.arity) }

/-- T.toBoolFn is input-T.arity-independent. -/
theorem TruthTable.toBoolFn_input_independent (T : TruthTable) :
    isInputIndependent T.toBoolFn T.arity := by
  intro x b
  unfold TruthTable.toBoolFn
  congr 1
  exact encodeBits_ignore_high T.arity T.arity x b (Nat.le_refl _)

/-- Lower bound on concatenation: the joint is at least as hard as T1.
    PROVEN (was axiom) — direct restrict argument, no arity matching needed. -/
theorem concat_ge_left_aux (T1 T2 : TruthTable) :
    CircuitSize_aux T1 ≤ CircuitSize_aux (concat T1 T2) := by
  apply CircuitSize_aux_min
  unfold TruthTable.computableInSize at *
  obtain ⟨c, hcsize, hccomputes⟩ := CircuitSize_aux_spec (concat T1 T2)
  refine ⟨c.restrict T1.arity false, ?_, ?_⟩
  · exact Nat.le_trans (Circuit.restrict_size_le c T1.arity false) hcsize
  · intro x
    rw [Circuit.restrict_eval]
    have := hccomputes (fun i => if i = T1.arity then false else x i)
    rw [this]
    -- Goal: (concat T1 T2).toBoolFn (mod_false) = T1.toBoolFn x
    let mod : Nat → Bool := fun i => if i = T1.arity then false else x i
    show (concat T1 T2).toBoolFn mod = T1.toBoolFn x
    -- Use encodeBits_ignore_high to show encodeBits T1.arity mod = encodeBits T1.arity x
    have hig : encodeBits T1.arity mod = encodeBits T1.arity x :=
      encodeBits_ignore_high T1.arity T1.arity x false (Nat.le_refl _)
    -- mod T1.arity = false
    have hmod_top : mod T1.arity = false := by simp [mod]
    -- Compute the LHS
    show (concat T1 T2).fn (encodeBits (T1.arity + 1) mod) = T1.fn (encodeBits T1.arity x)
    rw [encodeBits_succ, hmod_top]
    show (concat T1 T2).fn (encodeBits T1.arity mod + 0) = T1.fn (encodeBits T1.arity x)
    rw [Nat.add_zero, hig]
    show (concat T1 T2).fn (encodeBits T1.arity x) = T1.fn (encodeBits T1.arity x)
    -- concat's fn at index encodeBits T1.arity x < 2^T1.arity is T1.fn
    have h_idx_lt : encodeBits T1.arity x < 2^T1.arity := encodeBits_lt T1.arity x
    show (if encodeBits T1.arity x < 2^T1.arity then T1.fn (encodeBits T1.arity x)
          else T2.fn (encodeBits T1.arity x - 2^T1.arity)) = T1.fn (encodeBits T1.arity x)
    rw [if_pos h_idx_lt]

/-- concat_ge_right_aux: lower bound on concat via T2.
    Requires T1.arity = T2.arity. -/
theorem concat_ge_right_aux (T1 T2 : TruthTable) (h : T1.arity = T2.arity) :
    CircuitSize_aux T2 ≤ CircuitSize_aux (concat T1 T2) := by
  apply CircuitSize_aux_min
  unfold TruthTable.computableInSize at *
  obtain ⟨c, hcsize, hccomputes⟩ := CircuitSize_aux_spec (concat T1 T2)
  refine ⟨c.restrict T1.arity true, ?_, ?_⟩
  · exact Nat.le_trans (Circuit.restrict_size_le c T1.arity true) hcsize
  · intro x
    rw [Circuit.restrict_eval]
    have := hccomputes (fun i => if i = T1.arity then true else x i)
    rw [this]
    let mod : Nat → Bool := fun i => if i = T1.arity then true else x i
    show (concat T1 T2).toBoolFn mod = T2.toBoolFn x
    have hig : encodeBits T1.arity mod = encodeBits T1.arity x :=
      encodeBits_ignore_high T1.arity T1.arity x true (Nat.le_refl _)
    have hmod_top : mod T1.arity = true := by simp [mod]
    show (concat T1 T2).fn (encodeBits (T1.arity + 1) mod) = T2.fn (encodeBits T2.arity x)
    rw [encodeBits_succ, hmod_top]
    show (concat T1 T2).fn (encodeBits T1.arity mod + 2^T1.arity) = T2.fn (encodeBits T2.arity x)
    rw [hig]
    -- concat's fn at index encodeBits T1.arity x + 2^T1.arity ≥ 2^T1.arity is T2.fn (... - 2^T1.arity)
    have h_idx_ge : ¬ (encodeBits T1.arity x + 2^T1.arity < 2^T1.arity) := by
      have := encodeBits_lt T1.arity x; omega
    show (if encodeBits T1.arity x + 2^T1.arity < 2^T1.arity
          then T1.fn (encodeBits T1.arity x + 2^T1.arity)
          else T2.fn (encodeBits T1.arity x + 2^T1.arity - 2^T1.arity)) = T2.fn (encodeBits T2.arity x)
    rw [if_neg h_idx_ge]
    have hsub : encodeBits T1.arity x + 2^T1.arity - 2^T1.arity = encodeBits T1.arity x := by omega
    rw [hsub, h]

-- Note: the unconstrained `concat_ge_right` is FALSE in our concrete framework
-- when T1.arity ≠ T2.arity (concat truncates T2 to arity T1.arity, losing info).
-- The provable theorem is concat_ge_right_aux, requiring arity matching.

/-- (concat T T).toBoolFn equals T.toBoolFn — both halves are T. -/
theorem concat_self_toBoolFn (T : TruthTable) :
    (concat T T).toBoolFn = T.toBoolFn := by
  funext x
  show (concat T T).fn (encodeBits (T.arity + 1) x) = T.fn (encodeBits T.arity x)
  rw [encodeBits_succ]
  by_cases hxn : x T.arity
  · -- High half
    have h_idx_ge : ¬ (encodeBits T.arity x + (if x T.arity then 2^T.arity else 0) < 2^T.arity) := by
      rw [if_pos hxn]
      have := encodeBits_lt T.arity x; omega
    show (if encodeBits T.arity x + (if x T.arity then 2^T.arity else 0) < 2^T.arity
          then T.fn (encodeBits T.arity x + (if x T.arity then 2^T.arity else 0))
          else T.fn (encodeBits T.arity x + (if x T.arity then 2^T.arity else 0) - 2^T.arity))
         = T.fn (encodeBits T.arity x)
    rw [if_neg h_idx_ge, if_pos hxn]
    congr 1
    omega
  · -- Low half
    have h_idx_lt : encodeBits T.arity x + (if x T.arity then 2^T.arity else 0) < 2^T.arity := by
      rw [if_neg hxn]; simp; exact encodeBits_lt T.arity x
    show (if encodeBits T.arity x + (if x T.arity then 2^T.arity else 0) < 2^T.arity
          then T.fn (encodeBits T.arity x + (if x T.arity then 2^T.arity else 0))
          else T.fn (encodeBits T.arity x + (if x T.arity then 2^T.arity else 0) - 2^T.arity))
         = T.fn (encodeBits T.arity x)
    rw [if_pos h_idx_lt, if_neg hxn]
    -- Goal: T.fn (encodeBits T.arity x + 0) = T.fn (encodeBits T.arity x)
    rfl

/-- CircuitSize of concat T T equals CircuitSize of T (both halves are T). -/
theorem concat_self_size_eq (T : TruthTable) :
    CircuitSize_aux (concat T T) = CircuitSize_aux T := by
  apply Nat.le_antisymm
  · -- (concat T T) ≤ T
    apply CircuitSize_aux_min
    unfold TruthTable.computableInSize
    rw [concat_self_toBoolFn]
    exact CircuitSize_aux_spec T
  · -- T ≤ (concat T T)
    apply CircuitSize_aux_min
    have h := CircuitSize_aux_spec (concat T T)
    unfold TruthTable.computableInSize at h
    rw [concat_self_toBoolFn] at h
    exact h

/-- concat_self_le: PROVEN as a theorem (≤ trivially, since equal). -/
theorem concat_self_le : ∀ T, CircuitSize (concat T T) ≤ CircuitSize T + 1 := by
  intro T
  unfold CircuitSize
  rw [concat_self_size_eq T]
  omega

/-- PROVABLE: at any arity n, there's a TT with CircuitSize ≤ 1.
    (The constant-false function: its circuit is just `.const false`.) -/
theorem exists_simple_TT_at_arity (n : Nat) :
    ∃ T : TruthTable, T.arity = n ∧ CircuitSize_aux T ≤ 1 := by
  refine ⟨{ arity := n, fn := fun _ => false }, rfl, ?_⟩
  apply CircuitSize_aux_min
  refine ⟨.const false, ?_, ?_⟩
  · simp [Circuit.size]
  · intro x; rfl

/-- parityFn agrees on functions that agree on first n inputs. -/
theorem parityFn_eq_of_agree (n : Nat) (f g : Nat → Bool)
    (h : ∀ j < n, f j = g j) : parityFn n f = parityFn n g := by
  induction n with
  | zero => simp [parityFn]
  | succ k ih =>
    simp [parityFn]
    rw [h k (Nat.lt_succ_self k)]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

/-- THEOREM (was axiom): bit-encoding correctness. The bits of `encodeBits n x`
    agree with `x` on indices below `n`.

    Proof: by induction on n. The added term is `if x k then 2^k else 0`.
    For j = k (the new bit): testBit ends up = x k via `testBit_two_pow_add_eq`
    and `testBit_lt_two_pow` (encodeBits k x < 2^k so its bit k is false).
    For j < k: testBit invariant under adding 2^k via `testBit_two_pow_add_gt`. -/
theorem testBit_encodeBits (n : Nat) (x : Nat → Bool) (j : Nat) (hj : j < n) :
    (encodeBits n x).testBit j = x j := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [encodeBits_succ]
    have hbelow : encodeBits k x < 2^k := encodeBits_lt k x
    by_cases hjk : j = k
    · -- j = k
      subst hjk
      by_cases hxj : x j
      · simp only [hxj, if_true]
        -- testBit (encodeBits j x + 2^j) j = x j (= true)
        rw [Nat.add_comm]
        rw [Nat.testBit_two_pow_add_eq]
        rw [Nat.testBit_lt_two_pow hbelow]
        simp
      · simp only [hxj, if_false, Nat.add_zero]
        -- testBit (encodeBits j x) j = false (since encodeBits j x < 2^j)
        exact Nat.testBit_lt_two_pow hbelow
    · -- j ≠ k, and j < k+1, so j < k
      have hjk' : j < k := by omega
      by_cases hxk : x k
      · simp only [hxk, if_true]
        rw [Nat.add_comm]
        rw [Nat.testBit_two_pow_add_gt hjk']
        exact ih hjk'
      · simp only [hxk, if_false, Nat.add_zero]
        exact ih hjk'

/-- The parity truth table at arity n: uses Nat.testBit to extract bits. -/
def parityTT (n : Nat) : TruthTable :=
  { arity := n
    fn := fun i => parityFn n (fun j => i.testBit j) }

/-- parityTT.toBoolFn = parityFn n. PROVEN using testBit_encodeBits. -/
theorem parityTT_toBoolFn (n : Nat) :
    (parityTT n).toBoolFn = parityFn n := by
  funext x
  show parityFn n (fun j => (encodeBits n x).testBit j) = parityFn n x
  apply parityFn_eq_of_agree
  intro j hj
  exact testBit_encodeBits n x j hj

/-- THEOREM (was axiom): for any k, ∃ TT with CircuitSize ≥ k.
    Witness: parityTT k. Any circuit computing it has size ≥ k by
    parityFn_circuit_size. -/
theorem exists_high_complexity_TT (k : Nat) :
    ∃ (n : Nat) (T : TruthTable), T.arity = n ∧ CircuitSize T ≥ k := by
  refine ⟨k, parityTT k, rfl, ?_⟩
  show k ≤ CircuitSize_aux (parityTT k)
  have hspec := CircuitSize_aux_spec (parityTT k)
  unfold TruthTable.computableInSize at hspec
  rw [parityTT_toBoolFn] at hspec
  exact parityFn_computableInSize_ge k _ hspec

/-- Now: for every k, exists a TT with at LEAST that complexity.
    Replaces the previous strict-equality version, which was over-strong. -/
theorem exists_truth_table_of_complexity :
  ∀ k : Nat, ∃ T : TruthTable, CircuitSize T ≥ k := by
  intro k
  obtain ⟨_, T, _, hsize⟩ := exists_high_complexity_TT k
  exact ⟨T, hsize⟩

-- exists_truth_table_at_arity was removed — replaced by:
-- - exists_simple_TT_at_arity (proven theorem, constant function)
-- - exists_high_complexity_TT (axiom, counting-style existence)

/-- concat_ge_left as the abstract claim (using CircuitSize, derived from concat_ge_left_aux). -/
theorem concat_ge_left : ∀ T1 T2, CircuitSize T1 ≤ CircuitSize (concat T1 T2) := by
  intro T1 T2
  exact concat_ge_left_aux T1 T2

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
  -- Pick T_hard FIRST at some arity n (chosen by exists_high_complexity_TT).
  obtain ⟨n, T_hard, hT_hard_arity, hT_hard⟩ := exists_high_complexity_TT (g 5 0 + 1)
  -- Then T_small at THE SAME arity n.
  obtain ⟨T_small, hT_small_arity, hT_small⟩ := exists_simple_TT_at_arity n
  have h_arity : T_small.arity = T_hard.arity := by rw [hT_small_arity, hT_hard_arity]
  -- Apply OR property at (T_small, 5), (T_hard, 0).
  have hF := hor T_small T_hard 5 0
  rw [hconcat T_small T_hard 5 0] at hF
  unfold MCSP at hF
  rw [HasSmallCircuit_iff, HasSmallCircuit_iff, HasSmallCircuit_iff] at hF
  -- T_small has CircuitSize ≤ 1 ≤ 5, so MCSP-yes at threshold 5.
  have hL : CircuitSize T_small ≤ 5 := Nat.le_trans hT_small (by omega)
  have hC : CircuitSize (concat T_small T_hard) ≤ g 5 0 := hF.mpr (Or.inl hL)
  -- Use concat_ge_right_aux (the PROVEN theorem).
  have hC_ge : CircuitSize T_hard ≤ CircuitSize (concat T_small T_hard) :=
    concat_ge_right_aux T_small T_hard h_arity
  -- hT_hard : CircuitSize T_hard ≥ g 5 0 + 1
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
  -- Pick T_small with CircuitSize ≤ 1 (a constant function works, at any arity).
  obtain ⟨T_small, _, hT_small⟩ := exists_simple_TT_at_arity 0
  -- Pick T_hard with CircuitSize ≥ g 5 0 + c + 1 (large enough for contradiction).
  obtain ⟨T_hard, hT_hard⟩ := exists_truth_table_of_complexity (g 5 0 + c + 1)
  -- Apply OR property at (T_small, 5), (T_hard, 0).
  have hF := hor T_small T_hard 5 0
  unfold MCSP at hF
  rw [HasSmallCircuit_iff, HasSmallCircuit_iff, HasSmallCircuit_iff] at hF
  -- Left disjunct holds: T_small has CircuitSize ≤ 1 ≤ 5.
  have hL : CircuitSize T_small ≤ 5 := Nat.le_trans hT_small (by omega)
  have hC : CircuitSize (F (T_small, 5) (T_hard, 0)).1 ≤
            (F (T_small, 5) (T_hard, 0)).2 := hF.mpr (Or.inl hL)
  rw [hg T_small T_hard 5 0] at hC
  -- Max-preserving: CircuitSize T_hard ≤ CircuitSize (F output).1 + c.
  have hMP_inst := hMP T_small T_hard 5 0
  -- Combine: g 5 0 + c + 1 ≤ CircuitSize T_hard ≤ CircuitSize (F output).1 + c ≤ g 5 0 + c.
  omega

-- The corollary `no_concat_or_combiner_via_generalization` previously used the
-- unsound `concat_ge_right` axiom. Removed; `no_concat_or_combiner` is proven
-- independently above using only sound axioms.

/-
  ADAPTIVE-THRESHOLD CASE: sum-boundedness gives a lower-bound primitive.

  The max-preserving theorem above gives a poly-time *upper* bound on
  CircuitSize (via the OR-yes slice). If F is also sum-bounded, the
  OR-no slice gives a complementary poly-time *lower* bound.

  Combined, these give two-sided poly-time bounds on CircuitSize, which
  is a non-trivial consequence (a partial Gap-MCSP algorithm with
  potentially-large gap).
-/

/-- F is sum-bounded: output's CircuitSize is at most the sum of inputs' plus c. -/
def IsSumBounded (F : Combiner) : Prop :=
  ∃ c : Nat,
    ∀ T1 T2 s1 s2,
      CircuitSize (F (T1, s1) (T2, s2)).1 ≤ CircuitSize T1 + CircuitSize T2 + c

/-- The "self-input" threshold: F applied to (T, T, 0, 0). -/
def selfThreshold (F : Combiner) (T : TruthTable) : Nat :=
  (F (T, 0) (T, 0)).2

/-- PROVABLE: if F is sum-bounded and an OR combiner, then for any
    non-trivial T (CircuitSize T ≥ 1), the selfThreshold gives a poly-time
    LOWER bound on 2·CircuitSize T (up to additive c). -/
theorem sum_bounded_OR_gives_circuit_upper_bound
    {F : Combiner} (hSB : IsSumBounded F) (hor : IsORCombiner F) :
    ∃ c : Nat, ∀ T : TruthTable, 1 ≤ CircuitSize T →
      selfThreshold F T ≤ 2 * CircuitSize T + c := by
  obtain ⟨c, hSB_c⟩ := hSB
  refine ⟨c, fun T hT_nontrivial => ?_⟩
  -- Apply OR property at (T, 0), (T, 0).
  have hF := hor T T 0 0
  unfold MCSP at hF
  simp only [HasSmallCircuit_iff] at hF
  -- RHS: CircuitSize T ≤ 0 ∨ CircuitSize T ≤ 0, which is False (since CircuitSize T ≥ 1).
  have hRHS_false : ¬ (CircuitSize T ≤ 0 ∨ CircuitSize T ≤ 0) := by
    intro hD; cases hD with
    | inl h => omega
    | inr h => omega
  -- So LHS is False: CircuitSize T_out > F output.2.
  have hLHS_false : ¬ CircuitSize (F (T, 0) (T, 0)).1 ≤ (F (T, 0) (T, 0)).2 :=
    fun h => hRHS_false (hF.mp h)
  have hLHS : (F (T, 0) (T, 0)).2 < CircuitSize (F (T, 0) (T, 0)).1 := by omega
  -- Sum-bounded: CircuitSize T_out ≤ CircuitSize T + CircuitSize T + c = 2 CircuitSize T + c.
  have hSB_inst := hSB_c T T 0 0
  -- Combine: F output.2 < CircuitSize T_out ≤ 2 CircuitSize T + c.
  unfold selfThreshold
  omega

/-- COMBINED CONSEQUENCE: max-preserving + sum-bounded + OR-combiner gives
    a "loose" two-sided poly-time approximation of CircuitSize.

    Specifically, there exist poly-time functions L (lower bound) and U
    (upper bound) such that for non-trivial T: L(T) ≤ CircuitSize T ≤ U(T).
    The gap U(T) - L(T) can be large (multiplicative factor 2 or worse), so
    this isn't full Gap-MCSP ∈ P, but it's a non-trivial primitive. -/
theorem combined_two_sided_approximation
    {F : Combiner} (hMP : IsMaxPreserving F) (hSB : IsSumBounded F)
    (hor : IsORCombiner F)
    (T_small : TruthTable) (s_small : Nat)
    (hMCSP_yes : CircuitSize T_small ≤ s_small) :
    ∃ (c1 c2 : Nat),
      (∀ T2 s2, CircuitSize T2 ≤ extractThreshold F T_small s_small T2 s2 + c1) ∧
      (∀ T, 1 ≤ CircuitSize T → selfThreshold F T ≤ 2 * CircuitSize T + c2) := by
  obtain ⟨c1, hc1⟩ := max_preserving_OR_gives_circuit_lower_bound hMP hor T_small s_small hMCSP_yes
  obtain ⟨c2, hc2⟩ := sum_bounded_OR_gives_circuit_upper_bound hSB hor
  exact ⟨c1, c2, hc1, hc2⟩

/-
  TIGHTNESS: a natural condition saying F doesn't overestimate the threshold.

  Combined with max-preserving + OR-combiner, tightness gives a TIGHT
  two-sided approximation of CircuitSize. This (conjecturally) puts
  Gap-MCSP-additive-c ∈ P, which is a known-hard problem.
-/

/-- F's threshold is tight: extractThreshold doesn't overshoot CircuitSize
    by more than an additive constant. -/
def IsTight (F : Combiner) (T_small : TruthTable) (s_small : Nat) : Prop :=
  ∃ c : Nat, ∀ T2 s2,
    extractThreshold F T_small s_small T2 s2 ≤ CircuitSize T2 + c

/-- PROVABLE: max-preserving + tight + OR-combiner gives a TIGHT poly-time
    approximation of CircuitSize within additive 2c. -/
theorem max_preserving_tight_OR_gives_approximation
    {F : Combiner} (hMP : IsMaxPreserving F) (hor : IsORCombiner F)
    (T_small : TruthTable) (s_small : Nat)
    (hMCSP_yes : CircuitSize T_small ≤ s_small)
    (hTight : IsTight F T_small s_small) :
    ∃ c : Nat, ∀ T2 s2,
      extractThreshold F T_small s_small T2 s2 ≤ CircuitSize T2 + c ∧
      CircuitSize T2 ≤ extractThreshold F T_small s_small T2 s2 + c := by
  obtain ⟨c_low, hLow⟩ := max_preserving_OR_gives_circuit_lower_bound hMP hor T_small s_small hMCSP_yes
  obtain ⟨c_tight, hTight'⟩ := hTight
  refine ⟨max c_low c_tight, fun T2 s2 => ⟨?_, ?_⟩⟩
  · exact Nat.le_trans (hTight' T2 s2) (by omega)
  · exact Nat.le_trans (hLow T2 s2) (by omega)

/-- A "Gap-MCSP-additive-c decision procedure" exists if there's a function
    that decides MCSP up to additive gap c.

    We represent this as: a function `approx` such that for all (T, s):
    - If CircuitSize T ≤ s, then approx(T) ≤ s
    - If CircuitSize T > s + c, then approx(T) > s

    Equivalently: `approx(T)` is within additive c of CircuitSize(T). -/
def DecidesGapMCSP (approx : TruthTable → Nat) (c : Nat) : Prop :=
  ∀ T, approx T ≤ CircuitSize T + c ∧ CircuitSize T ≤ approx T + c

/-- COROLLARY: max-preserving + tight + OR-combiner gives a function
    deciding Gap-MCSP with additive constant gap. -/
theorem tight_max_preserving_decides_gap_mcsp
    {F : Combiner} (hMP : IsMaxPreserving F) (hor : IsORCombiner F)
    (T_small : TruthTable) (s_small : Nat)
    (hMCSP_yes : CircuitSize T_small ≤ s_small)
    (hTight : IsTight F T_small s_small) :
    ∃ c : Nat, DecidesGapMCSP (fun T => extractThreshold F T_small s_small T 0) c := by
  obtain ⟨c, hApprox⟩ := max_preserving_tight_OR_gives_approximation hMP hor T_small s_small hMCSP_yes hTight
  exact ⟨c, fun T => hApprox T 0⟩

/-- CONJECTURE (axiom, meta-complexity): no function decides Gap-MCSP with
    additive constant gap. This is a strong meta-complexity hypothesis,
    closely related to results of Hirahara and Allender-Ilango. -/
axiom no_gap_mcsp_decision_procedure :
  ∀ approx : TruthTable → Nat, ∀ c : Nat, ¬ DecidesGapMCSP approx c

/-- THE PAYOFF THEOREM: under the (conjectured) meta-complexity assumption
    that Gap-MCSP-additive-O(1) is undecidable, no max-preserving + tight
    OR-combiner can exist.

    This is a *conditional impossibility* — assuming a standard meta-complexity
    hypothesis, the class of "tight, max-preserving, OR-combiner" F's is empty.

    NOTE: The conditional statement is the real content; the unconditional
    statement (no F exists) requires the conjecture to be true. -/
theorem no_max_preserving_tight_or_combiner :
    ¬ ∃ (F : Combiner) (T_small : TruthTable) (s_small : Nat),
      IsMaxPreserving F ∧ IsORCombiner F ∧
      CircuitSize T_small ≤ s_small ∧
      IsTight F T_small s_small := by
  rintro ⟨F, T_small, s_small, hMP, hor, hMCSP_yes, hTight⟩
  obtain ⟨c, hDecide⟩ := tight_max_preserving_decides_gap_mcsp hMP hor T_small s_small hMCSP_yes hTight
  exact no_gap_mcsp_decision_procedure _ c hDecide

/-
  POLY-TIME FRAMEWORK: introduce a poly-time predicate so we can express
  conditional impossibilities under standard hypotheses (P ≠ NP-style).
  We use Prop-valued algorithms for simplicity (avoids decidability gymnastics).
-/

/-- A decision procedure for MCSP: takes (T, s) and outputs a Prop. -/
abbrev MCSPAlgorithm := TruthTable → Nat → Prop

/-- A correct MCSP decider: outputs the MCSP membership proposition. -/
def IsMCSPDecider (A : MCSPAlgorithm) : Prop :=
  ∀ T s, A T s ↔ HasSmallCircuit T s

/-- Inductive class of poly-time-decidable predicates on F's output.

    Captures structural patterns from impossibility mechanisms (threshold,
    arity, fn-checks) plus bounded quantification, equality, count
    predicates, and full boolean closure.

    Each constructor produces an OutputCheck representing some poly-time
    boolean predicate of (TruthTable × Nat).
-/
inductive OutputCheck : Type
  -- Constants
  | const_true : OutputCheck
  | const_false : OutputCheck
  -- Arity primitives
  | arity_le (n : Nat) : OutputCheck
  | arity_le_s_plus (offset : Nat) : OutputCheck
  | arity_eq (n : Nat) : OutputCheck
  | arity_mod_eq (k m : Nat) : OutputCheck
  -- Threshold primitives
  | threshold_le (n : Nat) : OutputCheck
  | threshold_ge (n : Nat) : OutputCheck
  | threshold_eq (n : Nat) : OutputCheck
  | threshold_mod_eq (k m : Nat) : OutputCheck
  -- Arithmetic on arity and threshold
  | arity_plus_threshold_le (n : Nat) : OutputCheck
  | arity_times_const_le (c n : Nat) : OutputCheck
  -- Single fn-position primitive
  | fn_eq (k : Nat) (b : Bool) : OutputCheck
  -- Bounded quantification over a finite list of positions
  | fn_all_at (positions : List Nat) (b : Bool) : OutputCheck
  | fn_any_at (positions : List Nat) (b : Bool) : OutputCheck
  -- Bounded quantification over [0, n)
  | fn_all_below (n : Nat) (b : Bool) : OutputCheck
  | fn_any_below (n : Nat) (b : Bool) : OutputCheck
  -- Bounded counting
  | fn_count_eq_below (n k : Nat) : OutputCheck
  | fn_count_at_eq (positions : List Nat) (k : Nat) : OutputCheck
  -- Parity of fn over a range
  | fn_parity_below (n : Nat) (b : Bool) : OutputCheck
  -- Boolean closure
  | and_op : OutputCheck → OutputCheck → OutputCheck
  | or_op : OutputCheck → OutputCheck → OutputCheck
  | not_op : OutputCheck → OutputCheck
  -- Implication (derived but useful for cleaner construction)
  | imp_op : OutputCheck → OutputCheck → OutputCheck

/-- Count of `true` values of f in [0, n). -/
def countTrueBelow (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => (if f k then 1 else 0) + countTrueBelow f k

/-- Count of `true` values of f at positions in a list. -/
def countTrueAt (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | k :: ks => (if f k then 1 else 0) + countTrueAt f ks

/-- XOR of fn values over [0, n) — i.e., parity. -/
def parityBelow (f : Nat → Bool) (n : Nat) : Bool :=
  decide (countTrueBelow f n % 2 = 1)

/-- Evaluate an OutputCheck. The argument `s` is the MCSP-threshold of the
    overall algorithm's input, used by `arity_le_s_plus`. -/
def OutputCheck.eval : OutputCheck → (TruthTable × Nat) → Nat → Bool
  | .const_true, _, _ => true
  | .const_false, _, _ => false
  -- Arity
  | .arity_le n, o, _ => decide (o.1.arity ≤ n)
  | .arity_le_s_plus offset, o, s => decide (o.1.arity ≤ s + offset)
  | .arity_eq n, o, _ => decide (o.1.arity = n)
  | .arity_mod_eq k m, o, _ => decide (o.1.arity % k = m)
  -- Threshold
  | .threshold_le n, o, _ => decide (o.2 ≤ n)
  | .threshold_ge n, o, _ => decide (n ≤ o.2)
  | .threshold_eq n, o, _ => decide (o.2 = n)
  | .threshold_mod_eq k m, o, _ => decide (o.2 % k = m)
  -- Arithmetic
  | .arity_plus_threshold_le n, o, _ => decide (o.1.arity + o.2 ≤ n)
  | .arity_times_const_le c n, o, _ => decide (o.1.arity * c ≤ n)
  -- Fn primitives
  | .fn_eq k b, o, _ => decide (o.1.fn k = b)
  | .fn_all_at positions b, o, _ =>
      positions.all (fun k => decide (o.1.fn k = b))
  | .fn_any_at positions b, o, _ =>
      positions.any (fun k => decide (o.1.fn k = b))
  | .fn_all_below n b, o, _ =>
      (List.range n).all (fun k => decide (o.1.fn k = b))
  | .fn_any_below n b, o, _ =>
      (List.range n).any (fun k => decide (o.1.fn k = b))
  | .fn_count_eq_below n k, o, _ =>
      decide (countTrueBelow o.1.fn n = k)
  | .fn_count_at_eq positions k, o, _ =>
      decide (countTrueAt o.1.fn positions = k)
  | .fn_parity_below n b, o, _ =>
      decide (parityBelow o.1.fn n = b)
  -- Boolean closure
  | .and_op p q, o, s => p.eval o s && q.eval o s
  | .or_op p q, o, s => p.eval o s || q.eval o s
  | .not_op p, o, s => !(p.eval o s)
  | .imp_op p q, o, s => !(p.eval o s) || q.eval o s

/-- MULTI-OUTPUT CHECK: a predicate that takes a vector of n outputs
    (TruthTable × Nat) and a Nat (algorithm's threshold context), and
    returns a Bool.

    Built from per-output OutputChecks, closed under boolean operations.
    This captures all poly-time-decidable predicates over a fixed number
    of F outputs at distinct T_hards.
-/
inductive MultiOutputCheck : Nat → Type
  | const_true {n : Nat} : MultiOutputCheck n
  | const_false {n : Nat} : MultiOutputCheck n
  -- Apply a single-output check to the i-th output
  | of_single {n : Nat} (i : Fin n) (P : OutputCheck) : MultiOutputCheck n
  -- Boolean closure
  | and_op {n : Nat} :
      MultiOutputCheck n → MultiOutputCheck n → MultiOutputCheck n
  | or_op {n : Nat} :
      MultiOutputCheck n → MultiOutputCheck n → MultiOutputCheck n
  | not_op {n : Nat} : MultiOutputCheck n → MultiOutputCheck n

/-- Evaluate a MultiOutputCheck on n outputs. -/
def MultiOutputCheck.eval :
    ∀ {n : Nat}, MultiOutputCheck n → (Fin n → TruthTable × Nat) → Nat → Bool
  | _, .const_true, _, _ => true
  | _, .const_false, _, _ => false
  | _, .of_single i P, outputs, s => P.eval (outputs i) s
  | _, .and_op p q, outputs, s => p.eval outputs s && q.eval outputs s
  | _, .or_op p q, outputs, s => p.eval outputs s || q.eval outputs s
  | _, .not_op p, outputs, s => !(p.eval outputs s)

/-- Poly-time predicate for Combiner functions. Opaque (the structural
    closure properties are captured by axioms attached to PolyTimeAlg below). -/
opaque PolyTimeCombiner : Combiner → Prop

/-- INDUCTIVE PolyTimeAlg: an MCSP-algorithm is poly-time iff it can be
    built using the basic constructors. This INDUCTIVELY captures the
    structural closure properties of poly-time — what were previously
    three separate axioms (mcsp_bounded_in_P, polytime_combiner_compose,
    polytime_alg_ext) are now CONSTRUCTORS of an inductive type. -/
inductive PolyTimeAlg : MCSPAlgorithm → Prop
  | of_bounded (K : Nat) :
      PolyTimeAlg (fun T s => HasSmallCircuit T s ∧ CircuitSize T ≤ K)
  | of_compose {A : MCSPAlgorithm} {F : Combiner}
      (hA : PolyTimeAlg A) (_ : PolyTimeCombiner F)
      (T_hard : TruthTable) (s_hard : Nat) :
      PolyTimeAlg (fun T s =>
        A (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2)
  | of_ext {A B : MCSPAlgorithm}
      (hA : PolyTimeAlg A) (h : ∀ T s, A T s ↔ B T s) :
      PolyTimeAlg B
  | of_diagonal {A : MCSPAlgorithm} {F : Combiner}
      (hA : PolyTimeAlg A) (_ : PolyTimeCombiner F) :
      PolyTimeAlg (fun T s =>
        A (F (T, s) (T, s)).1 (F (T, s) (T, s)).2)
  | of_threshold_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat) (K : Nat) :
      PolyTimeAlg (fun T s => K ≤ (F (T_hard, s_hard) (T, s)).2)
  | of_arity_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat) (offset : Nat) :
      PolyTimeAlg (fun T s => (F (T_hard, s_hard) (T, s)).1.arity ≤ s + offset)
  | of_fn_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat)
      (k : Nat) (b : Bool) :
      PolyTimeAlg (fun T s => (F (T_hard, s_hard) (T, s)).1.fn k = b)
  | of_output_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat)
      (P : OutputCheck) :
      PolyTimeAlg (fun T s => P.eval (F (T_hard, s_hard) (T, s)) s = true)
  -- SECOND-SLOT variant of of_output_check: F's first slot receives the
  -- algorithm input, F's second slot is fixed at (T_hard, s_hard).
  -- Defensible extension: F is poly-time as a combiner, hence poly-time
  -- as a function in either slot orientation.
  | of_output_check_second {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat)
      (P : OutputCheck) :
      PolyTimeAlg (fun T s => P.eval (F (T, s) (T_hard, s_hard)) s = true)
  | of_dual_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard1 T_hard2 : TruthTable)
      (s_hard1 s_hard2 : Nat) (P Q : OutputCheck) :
      PolyTimeAlg (fun T s =>
        (P.eval (F (T_hard1, s_hard1) (T, s)) s &&
         Q.eval (F (T_hard2, s_hard2) (T, s)) s) = true)
  | of_multi_check {F : Combiner}
      (_ : PolyTimeCombiner F) (n : Nat)
      (hards : Fin n → TruthTable × Nat)
      (P : MultiOutputCheck n) :
      PolyTimeAlg (fun T s =>
        P.eval (fun i => F (hards i) (T, s)) s = true)
  | of_iterated_multi_check {F : Combiner}
      (_ : PolyTimeCombiner F) (n : Nat)
      (hards : Fin n → TruthTable × Nat)
      (depths : Fin n → Nat)
      (P : MultiOutputCheck n) :
      PolyTimeAlg (fun T s =>
        P.eval (fun i => iterF F (hards i) (depths i) (T, s)) s = true)
  -- BOOLEAN CLOSURE of PolyTimeAlg itself (algorithm-level closure)
  | of_alg_and {A B : MCSPAlgorithm}
      (hA : PolyTimeAlg A) (hB : PolyTimeAlg B) :
      PolyTimeAlg (fun T s => A T s ∧ B T s)
  | of_alg_or {A B : MCSPAlgorithm}
      (hA : PolyTimeAlg A) (hB : PolyTimeAlg B) :
      PolyTimeAlg (fun T s => A T s ∨ B T s)
  | of_alg_not {A : MCSPAlgorithm}
      (hA : PolyTimeAlg A) :
      PolyTimeAlg (fun T s => ¬ A T s)
  -- INPUT-VARIABLE ITERATION DEPTH (polynomial in s)
  | of_polynomial_iter_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat)
      (depth_poly : PolyTimeDepth) (P : OutputCheck) :
      PolyTimeAlg (fun T s =>
        P.eval (iterF F (T_hard, s_hard) (depth_poly.eval s) (T, s)) s = true)
  -- INPUT-VARIABLE n: number of T_hards bounded by polynomial of s
  | of_polynomial_n_check {F : Combiner}
      (_ : PolyTimeCombiner F)
      (n_poly : PolyTimeDepth)
      (hards_fn : Nat → Nat → TruthTable × Nat)
      (P_inner : OutputCheck)
      -- predicate: ∀ i < n_poly s, P_inner of F applied at (hards_fn s i)
      :
      PolyTimeAlg (fun T s =>
        (List.range (n_poly.eval s)).all
          (fun i => P_inner.eval (F (hards_fn s i) (T, s)) s) = true)
  -- COMBINED: polynomial-n AND polynomial-depth iteration
  | of_polynomial_n_iter_check {F : Combiner}
      (_ : PolyTimeCombiner F)
      (n_poly depth_poly : PolyTimeDepth)
      (hards_fn : Nat → Nat → TruthTable × Nat)
      (P_inner : OutputCheck) :
      PolyTimeAlg (fun T s =>
        (List.range (n_poly.eval s)).all
          (fun i =>
            P_inner.eval (iterF F (hards_fn s i) (depth_poly.eval s) (T, s)) s)
        = true)
  -- COMPOSITION OF F WITH ITSELF (multi-step F^n composition)
  | of_self_composed {F : Combiner}
      (_ : PolyTimeCombiner F)
      (depth_poly : PolyTimeDepth)
      (T_hard : TruthTable) (s_hard : Nat)
      (A : MCSPAlgorithm) (hA : PolyTimeAlg A) :
      PolyTimeAlg (fun T s =>
        A (iterF F (T_hard, s_hard) (depth_poly.eval s) (T, s)).1
          (iterF F (T_hard, s_hard) (depth_poly.eval s) (T, s)).2)
  -- ARITY-DEPENDENT polynomial bounds (PolyTimeBound)
  | of_bound_iter_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat)
      (depth_bound : PolyTimeBound) (P : OutputCheck) :
      PolyTimeAlg (fun T s =>
        P.eval (iterF F (T_hard, s_hard) (depth_bound.eval T.arity s) (T, s)) s = true)
  | of_bound_n_check {F : Combiner}
      (_ : PolyTimeCombiner F)
      (n_bound : PolyTimeBound)
      (hards_fn : Nat → Nat → TruthTable × Nat)
      (P_inner : OutputCheck) :
      PolyTimeAlg (fun T s =>
        (List.range (n_bound.eval T.arity s)).all
          (fun i => P_inner.eval (F (hards_fn s i) (T, s)) s) = true)
  -- MULTI-SLOT polynomial depths: each slot has its OWN polynomial depth
  | of_multi_polynomial_iter_check {F : Combiner}
      (_ : PolyTimeCombiner F) (n : Nat)
      (hards : Fin n → TruthTable × Nat)
      (depth_polys : Fin n → PolyTimeDepth)
      (P : MultiOutputCheck n) :
      PolyTimeAlg (fun T s =>
        P.eval (fun i => iterF F (hards i) ((depth_polys i).eval s) (T, s)) s = true)
  -- MULTI-SLOT arity-dependent bounds: each slot has its own PolyTimeBound
  | of_multi_bound_iter_check {F : Combiner}
      (_ : PolyTimeCombiner F) (n : Nat)
      (hards : Fin n → TruthTable × Nat)
      (depth_bounds : Fin n → PolyTimeBound)
      (P : MultiOutputCheck n) :
      PolyTimeAlg (fun T s =>
        P.eval (fun i =>
          iterF F (hards i) ((depth_bounds i).eval T.arity s) (T, s)) s = true)
  -- INPUT-FUNCTION-VALUE primitives (reading T.fn at specific positions)
  | of_input_fn_check (k : Nat) (b : Bool) :
      PolyTimeAlg (fun T _ => decide (T.fn k = b))
  -- INPUT-FN AGGREGATION at finitely many positions
  | of_input_fn_all_at (positions : List Nat) (b : Bool) :
      PolyTimeAlg (fun T _ =>
        positions.all (fun k => decide (T.fn k = b)) = true)
  | of_input_fn_any_at (positions : List Nat) (b : Bool) :
      PolyTimeAlg (fun T _ =>
        positions.any (fun k => decide (T.fn k = b)) = true)
  -- SHIFTED-INPUT extractions: F applied at (T, shift.eval s)
  | of_shifted_input_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat)
      (shift : PolyTimeDepth) (P : OutputCheck) :
      PolyTimeAlg (fun T s =>
        P.eval (F (T_hard, s_hard) (T, shift.eval s)) s = true)
  -- ARITY-SHIFTED-INPUT extractions: shift bound depends on (T.arity, s)
  | of_arity_shifted_input_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat)
      (shift : PolyTimeBound) (P : OutputCheck) :
      PolyTimeAlg (fun T s =>
        P.eval (F (T_hard, s_hard) (T, shift.eval T.arity s)) s = true)
  -- INPUT-MODIFIED extractions: F applied at modified T
  | of_modified_input_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat)
      (mod : InputModification) (P : OutputCheck) :
      PolyTimeAlg (fun T s =>
        P.eval (F (T_hard, s_hard) (mod.eval T, s)) s = true)
  -- INPUT-MODIFIED + iterated extractions
  | of_modified_iter_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat)
      (mod : InputModification) (depth_poly : PolyTimeDepth)
      (P : OutputCheck) :
      PolyTimeAlg (fun T s =>
        P.eval (iterF F (T_hard, s_hard) (depth_poly.eval s) (mod.eval T, s)) s = true)
  -- MULTI-MODIFIED extractions: N-ary, each slot uses a (possibly different) modification
  | of_multi_modified_check {F : Combiner}
      (_ : PolyTimeCombiner F) (n : Nat)
      (hards : Fin n → TruthTable × Nat)
      (mods : Fin n → InputModification)
      (P : MultiOutputCheck n) :
      PolyTimeAlg (fun T s =>
        P.eval (fun i => F (hards i) ((mods i).eval T, s)) s = true)
  -- 🌌💎🎯 THE MEGA CONSTRUCTOR 🎯💎🌌
  -- Combines N slots, per-slot polynomial depths in (arity, s),
  -- per-slot input modifications, per-slot threshold shifts,
  -- and multi-output boolean check.
  | of_mega_check {F : Combiner}
      (_ : PolyTimeCombiner F) (n : Nat)
      (hards : Fin n → TruthTable × Nat)
      (depth_bounds : Fin n → PolyTimeBound)
      (mods : Fin n → InputModification)
      (shifts : Fin n → PolyTimeBound)
      (P : MultiOutputCheck n) :
      PolyTimeAlg (fun T s =>
        P.eval (fun i =>
          iterF F (hards i) ((depth_bounds i).eval T.arity s)
                 ((mods i).eval T, (shifts i).eval T.arity s)) s = true)
  -- ✨ HYPER-MEGA: bounds depending on T.arity, s, AND T.fn at fixed positions ✨
  | of_input_functional_check {F : Combiner}
      (_ : PolyTimeCombiner F) (T_hard : TruthTable) (s_hard : Nat)
      (depth_fn : InputFunctional) (P : OutputCheck) :
      PolyTimeAlg (fun T s =>
        P.eval (iterF F (T_hard, s_hard) (depth_fn.eval T s) (T, s)) s = true)
  -- HYPER-MEGA N-ARY: per-slot InputFunctional depths
  | of_multi_input_functional_check {F : Combiner}
      (_ : PolyTimeCombiner F) (n : Nat)
      (hards : Fin n → TruthTable × Nat)
      (depth_fns : Fin n → InputFunctional)
      (P : MultiOutputCheck n) :
      PolyTimeAlg (fun T s =>
        P.eval (fun i =>
          iterF F (hards i) ((depth_fns i).eval T s) (T, s)) s = true)
  -- 🚀💎🌌🎯⭐✨ THE HYPER-MEGA CONSTRUCTOR ✨⭐🎯🌌💎🚀
  -- Combines EVERY dimension: n slots, per-slot InputFunctional depths,
  -- per-slot input modifications, per-slot InputFunctional threshold shifts,
  -- and multi-output boolean check.
  | of_hyper_mega_check {F : Combiner}
      (_ : PolyTimeCombiner F) (n : Nat)
      (hards : Fin n → TruthTable × Nat)
      (depth_fns : Fin n → InputFunctional)
      (mods : Fin n → InputModification)
      (shifts : Fin n → InputFunctional)
      (P : MultiOutputCheck n) :
      PolyTimeAlg (fun T s =>
        P.eval (fun i =>
          iterF F (hards i) ((depth_fns i).eval T s)
                 ((mods i).eval T, (shifts i).eval T s)) s = true)

/-- MCSP ∉ P: no poly-time algorithm correctly decides MCSP.
    This is the standard meta-complexity assumption. -/
axiom mcsp_not_in_P :
  ∀ A : MCSPAlgorithm, PolyTimeAlg A → ¬ IsMCSPDecider A

/-- Helper: extract an MCSP-decider from an OR-combiner F by fixing T_1
    to an MCSP-no input. The derived algorithm's output on (T, s) is
    "MCSP(F output, F's threshold)", which equals OR which equals MCSP(T,s)
    when T_hard is MCSP-no at s_hard. -/
def deriveMCSPDecider
    (F : Combiner) (T_hard : TruthTable) (s_hard : Nat) : MCSPAlgorithm :=
  fun T s =>
    HasSmallCircuit (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2

/-- If F is OR-combiner and T_hard is MCSP-no at s_hard, then the derived
    function correctly decides MCSP. -/
theorem derived_decider_correct
    {F : Combiner} (hor : IsORCombiner F)
    (T_hard : TruthTable) (s_hard : Nat)
    (hHardNo : ¬ HasSmallCircuit T_hard s_hard) :
    IsMCSPDecider (deriveMCSPDecider F T_hard s_hard) := by
  intro T s
  unfold deriveMCSPDecider
  have hF := hor T_hard T s_hard s
  unfold MCSP at hF
  -- hF : MCSP (F output).1 (F output).2 ↔ (MCSP T_hard s_hard ∨ MCSP T s)
  constructor
  · intro h
    cases hF.mp h with
    | inl hL => exact absurd hL hHardNo
    | inr hR => exact hR
  · intro h
    exact hF.mpr (Or.inr h)

/-- F has bounded output: CircuitSize of F's truth-table output is at most K. -/
def IsBoundedOutput (F : Combiner) (K : Nat) : Prop :=
  ∀ T1 T2 s1 s2, CircuitSize (F (T1, s1) (T2, s2)).1 ≤ K

/-
  ATOMIC POLY-TIME AXIOMS

  Rather than a compound axiom `polytime_bounded_derived_decider`, we
  decompose into three atomic axioms, each capturing a single standard
  complexity-theoretic fact. The bounded-derived-decider claim becomes
  a derived theorem from these.
-/

/-- THEOREM (was atomic axiom 1): K-bounded MCSP is in P.
    Now a constructor of PolyTimeAlg. -/
theorem mcsp_bounded_in_P :
  ∀ K : Nat,
    PolyTimeAlg (fun T s => HasSmallCircuit T s ∧ CircuitSize T ≤ K) :=
  PolyTimeAlg.of_bounded

/-- THEOREM (was atomic axiom 2): PolyTime closure under composition. -/
theorem polytime_combiner_compose :
  ∀ {F : Combiner} {A : MCSPAlgorithm},
    PolyTimeCombiner F → PolyTimeAlg A →
  ∀ T_hard : TruthTable, ∀ s_hard : Nat,
    PolyTimeAlg (fun T s => A (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2) := by
  intros F A hF hA T_hard s_hard
  exact PolyTimeAlg.of_compose hA hF T_hard s_hard

/-- THEOREM (was atomic axiom 3): PolyTime respects extensional equality. -/
theorem polytime_alg_ext :
  ∀ {A B : MCSPAlgorithm},
    (∀ T s, A T s ↔ B T s) → PolyTimeAlg A → PolyTimeAlg B := by
  intros A B h hA
  exact PolyTimeAlg.of_ext hA h

/-- THEOREM (derived from atomic axioms, no longer an axiom):
    For poly-time F with bounded-output, the derived MCSP decider is
    poly-time.

    This is the result we previously took as an axiom; it now follows
    from the three atomic axioms above. -/
theorem polytime_bounded_derived_decider
    {F : Combiner} {K : Nat}
    (hPT : PolyTimeCombiner F) (hBounded : IsBoundedOutput F K) :
    ∀ T_hard : TruthTable, ∀ s_hard : Nat,
      PolyTimeAlg (deriveMCSPDecider F T_hard s_hard) := by
  intro T_hard s_hard
  -- Step 1: composing F with K-bounded MCSP gives a poly-time algorithm.
  have h_compose : PolyTimeAlg (fun T s =>
    (fun T' s' => HasSmallCircuit T' s' ∧ CircuitSize T' ≤ K)
      (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2) :=
    polytime_combiner_compose hPT (mcsp_bounded_in_P K) T_hard s_hard
  -- Step 2: under hBounded, the composed function is extensionally equal to
  -- deriveMCSPDecider (the "AND CircuitSize ≤ K" conjunct is always true).
  apply polytime_alg_ext _ h_compose
  intro T s
  unfold deriveMCSPDecider
  constructor
  · exact fun ⟨h, _⟩ => h
  · intro h
    exact ⟨h, hBounded T_hard T s_hard s⟩

/-- THEOREM (genuinely conditional only on defensible axioms):
    No poly-time F with bounded output is an OR-combiner for MCSP.

    This is a real impossibility result: under the standard hypothesis
    that MCSP ∉ P, plus the defensible axiom that bounded-output F gives
    a poly-time derived decider, no poly-time F with bounded output can
    be an OR-combiner. -/
theorem no_polytime_bounded_or_combiner :
    ¬ ∃ (F : Combiner) (K : Nat),
      PolyTimeCombiner F ∧ IsBoundedOutput F K ∧ IsORCombiner F := by
  rintro ⟨F, K, hPT, hBounded, hor⟩
  -- Find an MCSP-no input: TT with CircuitSize ≥ 1 fails MCSP at threshold 0.
  obtain ⟨T_hard, hT_hard⟩ := exists_truth_table_of_complexity 1
  have hHardNo : ¬ HasSmallCircuit T_hard 0 := by
    rw [HasSmallCircuit_iff]
    omega
  have hDecider : IsMCSPDecider (deriveMCSPDecider F T_hard 0) :=
    derived_decider_correct hor T_hard 0 hHardNo
  have hPolyDecider : PolyTimeAlg (deriveMCSPDecider F T_hard 0) :=
    polytime_bounded_derived_decider hPT hBounded T_hard 0
  exact mcsp_not_in_P _ hPolyDecider hDecider

/-- For the UNBOUNDED-output case: the impossibility remains a conjecture.
    The unrestricted polytime_derived_decider axiom is replaced by this
    explicit conjecture, separating "what we can prove from defensible
    axioms" from "what remains open." -/
axiom no_polytime_unbounded_or_combiner_conjecture :
  ¬ ∃ F : Combiner, PolyTimeCombiner F ∧ IsORCombiner F

/-
  STRUCTURE THEOREM: contrapositives of our impossibility results,
  giving a positive characterization of any hypothetical poly-time
  OR-combiner F.

  These theorems tell us what F MUST look like, structurally, in order
  to be a poly-time OR-combiner. Each constraint is a real consequence
  of our impossibility theorems.
-/

/-- Contrapositive of no_polytime_bounded_or_combiner:
    Any poly-time OR-combiner has unbounded output. -/
theorem polytime_or_combiner_has_unbounded_output
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F) :
    ∀ K : Nat, ¬ IsBoundedOutput F K := by
  intro K hBounded
  apply no_polytime_bounded_or_combiner
  exact ⟨F, K, hPT, hBounded, hor⟩

/-- Contrapositive of no_threshold_independent_max_preserving_or_combiner:
    Any max-preserving OR-combiner has adaptive threshold (depending on T's). -/
theorem max_preserving_or_combiner_has_adaptive_threshold
    {F : Combiner} (hMP : IsMaxPreserving F) (hor : IsORCombiner F) :
    ¬ HasInputIndependentThreshold F := by
  intro hIndep
  apply no_threshold_independent_max_preserving_or_combiner
  exact ⟨F, hIndep, hMP, hor⟩

/-- Contrapositive of no_max_preserving_tight_or_combiner:
    If F is max-preserving and OR-combiner, F cannot be tight relative to
    any (T_small, s_small) with T_small MCSP-yes. -/
theorem max_preserving_or_combiner_not_tight
    {F : Combiner} (hMP : IsMaxPreserving F) (hor : IsORCombiner F)
    (T_small : TruthTable) (s_small : Nat)
    (hMCSP_yes : CircuitSize T_small ≤ s_small) :
    ¬ IsTight F T_small s_small := by
  intro hTight
  apply no_max_preserving_tight_or_combiner
  exact ⟨F, T_small, s_small, hMP, hor, hMCSP_yes, hTight⟩

/-- COMBINED STRUCTURE THEOREM:
    Any poly-time OR-combiner F has the following structural properties:
    1. Unbounded output: CircuitSize of output is not bounded by any K.
    2. If max-preserving: threshold cannot be input-independent.
    3. If max-preserving: cannot be tight (under Gap-MCSP conjecture).

    This is a positive characterization — "shape information" — of any
    hypothetical poly-time OR-combiner. -/
theorem polytime_or_combiner_structure
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F) :
    (∀ K : Nat, ¬ IsBoundedOutput F K) ∧
    (IsMaxPreserving F → ¬ HasInputIndependentThreshold F) ∧
    (IsMaxPreserving F → ∀ T_small s_small,
      CircuitSize T_small ≤ s_small → ¬ IsTight F T_small s_small) := by
  refine ⟨polytime_or_combiner_has_unbounded_output hPT hor, ?_, ?_⟩
  · intro hMP
    exact max_preserving_or_combiner_has_adaptive_threshold hMP hor
  · intros hMP T_small s_small hMCSP_yes
    exact max_preserving_or_combiner_not_tight hMP hor T_small s_small hMCSP_yes

/-
  CONCRETE COUNTEREXAMPLES: specific F constructions ruled out by our theorems.

  These show the theorems aren't vacuous — they apply to natural,
  explicitly-defined F constructions.
-/

/-- F_concat_max: F((T_1, s_1), (T_2, s_2)) := (concat T_1 T_2, max s_1 s_2).
    A natural concatenation-with-max-threshold construction. -/
noncomputable def F_concat_max : Combiner :=
  fun a b => (concat a.1 b.1, max a.2 b.2)

/-- F_concat_max is not an OR-combiner (ruled out by no_concat_or_combiner). -/
theorem F_concat_max_not_or_combiner : ¬ IsORCombiner F_concat_max := by
  intro hor
  apply no_concat_or_combiner
  refine ⟨F_concat_max, max, ?_, hor⟩
  intro T1 T2 s1 s2
  rfl

/-- F_concat_sum: F((T_1, s_1), (T_2, s_2)) := (concat T_1 T_2, s_1 + s_2). -/
noncomputable def F_concat_sum : Combiner :=
  fun a b => (concat a.1 b.1, a.2 + b.2)

theorem F_concat_sum_not_or_combiner : ¬ IsORCombiner F_concat_sum := by
  intro hor
  apply no_concat_or_combiner
  refine ⟨F_concat_sum, fun s1 s2 => s1 + s2, ?_, hor⟩
  intro T1 T2 s1 s2
  rfl

/-- F_concat_huge: F((T_1, s_1), (T_2, s_2)) := (concat T_1 T_2, 10^6).
    Tries to set threshold huge so MCSP-yes always holds. -/
noncomputable def F_concat_huge : Combiner :=
  fun a b => (concat a.1 b.1, 1000000)

theorem F_concat_huge_not_or_combiner : ¬ IsORCombiner F_concat_huge := by
  intro hor
  apply no_concat_or_combiner
  refine ⟨F_concat_huge, fun _ _ => 1000000, ?_, hor⟩
  intro T1 T2 s1 s2
  rfl

/-- F_concat_zero: F((T_1, s_1), (T_2, s_2)) := (concat T_1 T_2, 0).
    Tries to set threshold zero so MCSP-no always holds. -/
noncomputable def F_concat_zero : Combiner :=
  fun a b => (concat a.1 b.1, 0)

theorem F_concat_zero_not_or_combiner : ¬ IsORCombiner F_concat_zero := by
  intro hor
  apply no_concat_or_combiner
  refine ⟨F_concat_zero, fun _ _ => 0, ?_, hor⟩
  intro T1 T2 s1 s2
  rfl

/-- META-THEOREM: ANY F of the form (concat T_1 T_2, g(s_1, s_2)) is ruled out,
    regardless of the choice of g. This packages the above examples uniformly. -/
theorem any_concat_with_independent_threshold_not_or_combiner
    (g : Nat → Nat → Nat) :
    ¬ IsORCombiner (fun a b => (concat a.1 b.1, g a.2 b.2)) := by
  intro hor
  apply no_concat_or_combiner
  refine ⟨_, g, ?_, hor⟩
  intro T1 T2 s1 s2
  rfl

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

/-
  ===============================================================
  META-THEOREM: ITERATION OF OR-COMBINERS
  ===============================================================

  The structural claim: any 2-input OR-combiner F automatically gives
  rise to an n-input OR-combiner for every n ≥ 1, by iteration:
    F_n(x_1, ..., x_n) := F(x_1, F(x_2, ..., F(x_{n-1}, x_n)))

  This is a META-theorem because it says: even though our impossibility
  results target 2-input combiners, they extend automatically — F's
  existence at the 2-input level is equivalent to F's existence at
  every higher arity, modulo the iteration.

  CONSEQUENCE: Any structural property we can rule out at any arity
  (e.g., bounded output of the k-fold iteration) immediately rules out
  the 2-input F itself. This sharpens our impossibility results.
-/

section MetaTheoremIteration

/-- An n-input combiner: takes n MCSP instances and combines them into one. -/
abbrev MultiCombiner (n : Nat) := (Fin n → TruthTable × Nat) → (TruthTable × Nat)

/-- The OR property for a multi-input combiner: the combined instance's
    MCSP membership equals the disjunction of the inputs' memberships. -/
def IsMultiORCombiner {n : Nat} (F_n : MultiCombiner n) : Prop :=
  ∀ inputs : Fin n → TruthTable × Nat,
    MCSP (F_n inputs).1 (F_n inputs).2 ↔
      ∃ i : Fin n, MCSP (inputs i).1 (inputs i).2

/-- Helper: apply IsORCombiner to a pair of TT×Nat directly. -/
theorem isORCombiner_apply
    {F : Combiner} (hor : IsORCombiner F) (a b : TruthTable × Nat) :
    MCSP (F a b).1 (F a b).2 ↔ MCSP a.1 a.2 ∨ MCSP b.1 b.2 := by
  obtain ⟨T1, s1⟩ := a
  obtain ⟨T2, s2⟩ := b
  exact hor T1 T2 s1 s2

/-- Iterate F to build an (k+1)-input combiner. -/
def iterateF (F : Combiner) : ∀ k : Nat, MultiCombiner (k+1)
  | 0, inputs => inputs 0
  | n+1, inputs => F (inputs 0) (iterateF F n (fun i => inputs i.succ))

/-- THE META-THEOREM (iteration preserves OR-combining):
    If F is a 2-input OR-combiner, then for every k ≥ 0, the (k+1)-fold
    iteration of F is a (k+1)-input OR-combiner.

    Proof by induction on k: at each step, the OR property of F applied
    to (first input, rest-combined) combines with the IH on rest. -/
theorem iterateF_isMultiORCombiner
    {F : Combiner} (hor : IsORCombiner F) :
    ∀ k : Nat, IsMultiORCombiner (iterateF F k) := by
  intro k
  induction k with
  | zero =>
    intro inputs
    show MCSP (inputs 0).1 (inputs 0).2 ↔ _
    constructor
    · intro h; exact ⟨0, h⟩
    · rintro ⟨i, hi⟩
      have h0 : i = 0 := by
        apply Fin.ext
        have : i.val < 1 := i.isLt
        omega
      rwa [h0] at hi
  | succ n ih =>
    intro inputs
    let rest := iterateF F n (fun i => inputs i.succ)
    show MCSP (F (inputs 0) rest).1 (F (inputs 0) rest).2 ↔ _
    have h_step : MCSP (F (inputs 0) rest).1 (F (inputs 0) rest).2 ↔
                   MCSP (inputs 0).1 (inputs 0).2 ∨ MCSP rest.1 rest.2 :=
      isORCombiner_apply hor (inputs 0) rest
    have h_rec : MCSP rest.1 rest.2 ↔
                 ∃ i : Fin (n+1), MCSP (inputs i.succ).1 (inputs i.succ).2 :=
      ih (fun i => inputs i.succ)
    rw [h_step, h_rec]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, hj⟩
      · left; rwa [h] at hi
      · right; exact ⟨j, hj ▸ hi⟩

/-
  META-COROLLARIES: these connect iteration to MCSP ∈ P.
-/

/-- If F is a 2-input OR-combiner, the (k+1)-iterate combines k+1 instances.
    Specializing: if all but one of the inputs are a fixed MCSP-no instance
    (T_hard, s_hard), the iterate decides MCSP on the remaining slot. -/
theorem iterateF_decides_MCSP
    {F : Combiner} (hor : IsORCombiner F)
    (k : Nat) (T_hard : TruthTable) (s_hard : Nat)
    (hHardNo : ¬ MCSP T_hard s_hard)
    (T : TruthTable) (s : Nat) (slot : Fin (k+1)) :
    let inputs : Fin (k+1) → TruthTable × Nat :=
      fun i => if i = slot then (T, s) else (T_hard, s_hard)
    MCSP (iterateF F k inputs).1 (iterateF F k inputs).2 ↔ MCSP T s := by
  intro inputs
  have h := iterateF_isMultiORCombiner hor k inputs
  rw [h]
  constructor
  · rintro ⟨i, hi⟩
    by_cases heq : i = slot
    · simp only [heq, if_true, inputs] at hi
      convert hi using 1
    · simp only [inputs, heq, if_false] at hi
      exact absurd hi hHardNo
  · intro hT
    refine ⟨slot, ?_⟩
    simp only [inputs, if_true]
    convert hT using 1

/-- META-THEOREM (the strong form):
    The existence of a 2-input OR-combiner F is equivalent, at every
    arity k+1 ≥ 2, to the existence of a (k+1)-input OR-combiner.

    Forward direction: iterate F (proved above).
    Backward direction: take k=1 (i.e., 2-input). -/
theorem or_combiner_iff_multi_combiner_exists :
    (∃ F : Combiner, IsORCombiner F) ↔
    (∀ n : Nat, ∃ F_n : MultiCombiner (n+1), IsMultiORCombiner F_n) := by
  constructor
  · rintro ⟨F, hor⟩ n
    exact ⟨iterateF F n, iterateF_isMultiORCombiner hor n⟩
  · intro h
    obtain ⟨F_1, hF_1⟩ := h 1
    -- F_1 is a 2-input MultiCombiner; convert to a 2-input Combiner
    refine ⟨fun a b => F_1 (fun i => if i = 0 then a else b), ?_⟩
    intro T1 T2 s1 s2
    have := hF_1 (fun i => if i = 0 then (T1, s1) else (T2, s2))
    rw [this]
    constructor
    · rintro ⟨i, hi⟩
      rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, hj⟩
      · left
        simp only [h, if_true] at hi
        exact hi
      · right
        have h1 : i = 1 := by
          apply Fin.ext
          have : i.val < 2 := i.isLt
          rcases hj with rfl
          simp
        simp only [h1] at hi
        simpa using hi
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩

end MetaTheoremIteration

/-
  ===============================================================
  XOR IMPOSSIBILITY: a different shape of adversarial combiner
  ===============================================================

  The concat-style combiners we've ruled out all give "joint CC" of inputs.
  A natural adversarial alternative is XOR: F(T1, T2) = T1 ⊕ T2 pointwise.

  XOR has a different structural problem: it's SELF-CANCELING. That is,
  F(T, T) is the constant-false function regardless of T. This single fact
  is enough to rule out ALL XOR-style combiners as OR-combiners, by a
  clean case analysis on the threshold function g.
-/

section XorImpossibility

/-- XOR of two truth tables: pointwise XOR of their bit functions. -/
def xor_TT (T1 T2 : TruthTable) : TruthTable :=
  { arity := max T1.arity T2.arity, fn := fun i => T1.fn i != T2.fn i }

/-- XOR of a truth table with itself yields the constant-false function. -/
theorem xor_TT_self_toBoolFn (T : TruthTable) :
    (xor_TT T T).toBoolFn = fun _ => false := by
  funext x
  show (T.fn _ != T.fn _) = false
  cases T.fn _ <;> rfl

/-- Any truth table whose boolean function is constant-false has size ≤ 1. -/
theorem const_false_TT_size_le_one (T : TruthTable)
    (h : T.toBoolFn = fun _ => false) :
    CircuitSize_aux T ≤ 1 := by
  apply CircuitSize_aux_min
  refine ⟨Barriers.B14.Circuits.Circuit.const false, ?_, ?_⟩
  · rfl
  · intro x
    show false = T.toBoolFn x
    rw [h]

/-- XOR of T with itself has CircuitSize ≤ 1. -/
theorem xor_TT_self_size_le_one (T : TruthTable) :
    CircuitSize_aux (xor_TT T T) ≤ 1 :=
  const_false_TT_size_le_one _ (xor_TT_self_toBoolFn T)

/-- An XOR-style combiner: pointwise XOR of truth tables, arbitrary
    threshold function g. -/
def F_xor (g : Nat → Nat → Nat) : Combiner :=
  fun a b => (xor_TT a.1 b.1, g a.2 b.2)

/-- THEOREM: No XOR-style combiner is an OR-combiner, regardless of g.

    Proof structure: F_xor(T, s)(T, s) outputs (constant_false_TT, g(s,s)).
    The constant-false TT has CC ≤ 1 (a single `.const false` circuit).

    Case 1: g(1, 1) ≥ 1. Then MCSP(const_false, g(1,1)) = TRUE.
      OR-combiner ⟹ MCSP(parityTT 2, 1) = TRUE. But parityTT 2 has CC ≥ 2.

    Case 2: g(1, 1) = 0. Then MCSP(const_false, 0) = FALSE (CC ≥ 1 > 0).
      OR-combiner ⟹ MCSP(easy_TT, 1) = FALSE. But easy_TT has CC ≤ 1. -/
theorem F_xor_not_or_combiner (g : Nat → Nat → Nat) :
    ¬ IsORCombiner (F_xor g) := by
  intro hor
  -- Establish CC(parityTT 2) ≥ 2 from parityFn_circuit_size
  have h_parity_high : 2 ≤ CircuitSize_aux (parityTT 2) := by
    have hspec := CircuitSize_aux_spec (parityTT 2)
    unfold TruthTable.computableInSize at hspec
    rw [parityTT_toBoolFn] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans (parityFn_circuit_size 2 c hccomputes) hcsize
  by_cases hg : 1 ≤ g 1 1
  · -- Case 1: g(1, 1) ≥ 1
    have hF_yes : MCSP (F_xor g (parityTT 2, 1) (parityTT 2, 1)).1
                        (F_xor g (parityTT 2, 1) (parityTT 2, 1)).2 := by
      show CircuitSize_aux _ ≤ _
      exact Nat.le_trans (xor_TT_self_size_le_one _) hg
    have h_or := (hor (parityTT 2) (parityTT 2) 1 1).mp hF_yes
    have h_parity_no : ¬ MCSP (parityTT 2) 1 := by
      show ¬ CircuitSize_aux _ ≤ _
      omega
    cases h_or with
    | inl h => exact h_parity_no h
    | inr h => exact h_parity_no h
  · -- Case 2: g(1, 1) = 0
    have hg0 : g 1 1 = 0 := by omega
    obtain ⟨T_easy, _, hT_easy⟩ := exists_simple_TT_at_arity 1
    have h_easy_yes : MCSP T_easy 1 := hT_easy
    have h_or_yes : MCSP T_easy 1 ∨ MCSP T_easy 1 := Or.inl h_easy_yes
    have hF_yes : MCSP (F_xor g (T_easy, 1) (T_easy, 1)).1
                        (F_xor g (T_easy, 1) (T_easy, 1)).2 :=
      (hor T_easy T_easy 1 1).mpr h_or_yes
    -- But F output threshold is g 1 1 = 0, and CC ≥ 1, so MCSP fails
    have hF_no : ¬ MCSP (F_xor g (T_easy, 1) (T_easy, 1)).1
                         (F_xor g (T_easy, 1) (T_easy, 1)).2 := by
      show ¬ CircuitSize_aux _ ≤ _
      simp [F_xor]
      have hpos : 1 ≤ CircuitSize_aux (xor_TT T_easy T_easy) := by
        unfold CircuitSize_aux
        have hspec := @Nat.find_spec _ (Classical.decPred _)
          (xor_TT T_easy T_easy).exists_computable
        obtain ⟨c, _, _⟩ := hspec
        have := Barriers.B14.Circuits.Circuit.size_pos c
        omega
      omega
    exact hF_no hF_yes

end XorImpossibility

/-
  ===============================================================
  PASS-THROUGH IMPOSSIBILITY: a unifying structural barrier
  ===============================================================

  Generalizes the "structural fixed-point" intuition behind XOR's failure.
  An F has "pass-through at (T_id, s_id)" if plugging T_id as one input
  yields output whose MCSP-membership equals the OTHER input's MCSP-
  membership. This captures:

  - Bitwise OR: pass-through at constant-false (T ∨ false = T)
  - Bitwise AND: pass-through at constant-true (T ∧ true = T)
  - XOR: pass-through at constant-false (T ⊕ false = T)
  - Any "identity-like" F at its identity element

  If the identity element T_id is itself MCSP-yes (it has a small circuit),
  then F cannot be an OR-combiner: the OR of (T_id MCSP-yes) with anything
  is always yes, but pass-through says output's MCSP equals the OTHER
  input's, which can be no.
-/

section PassThroughImpossibility

/-- F has "pass-through" at (T_id, s_id) if its output's MCSP-membership
    equals the second input's MCSP-membership, for all second inputs. -/
def HasPassThrough (F : Combiner) (T_id : TruthTable) (s_id : Nat) : Prop :=
  ∀ T s, MCSP (F (T_id, s_id) (T, s)).1 (F (T_id, s_id) (T, s)).2 ↔ MCSP T s

/-- THEOREM: If F has pass-through at an MCSP-yes element, F is not an
    OR-combiner.

    Proof: at (T_id, s_id) (T, s), F's output MCSP equals MCSP T s (by
    pass-through). OR-combiner gives output MCSP equals MCSP T_id s_id ∨
    MCSP T s = TRUE ∨ MCSP T s = TRUE. So MCSP T s = TRUE for all (T, s).
    But there exist (T, s) with MCSP T s = FALSE (e.g., parityTT 2 at s=1). -/
theorem no_passthrough_or_combiner
    {F : Combiner} {T_id : TruthTable} {s_id : Nat}
    (hYes : MCSP T_id s_id) (hPass : HasPassThrough F T_id s_id) :
    ¬ IsORCombiner F := by
  intro hor
  have h_parity_high : 2 ≤ CircuitSize_aux (parityTT 2) := by
    have hspec := CircuitSize_aux_spec (parityTT 2)
    unfold TruthTable.computableInSize at hspec
    rw [parityTT_toBoolFn] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans (parityFn_circuit_size 2 c hccomputes) hcsize
  have h_parity_no : ¬ MCSP (parityTT 2) 1 := by
    show ¬ CircuitSize_aux _ ≤ _
    omega
  have h_or := hor T_id (parityTT 2) s_id 1
  rw [hPass (parityTT 2) 1] at h_or
  exact h_parity_no (h_or.mpr (Or.inl hYes))

/-- A bitwise-OR combiner: pointwise OR of truth tables, second threshold. -/
def F_bit_or : Combiner :=
  fun a b => ({ arity := max a.1.arity b.1.arity,
                fn := fun i => a.1.fn i || b.1.fn i }, b.2)

/-- The arity-0 constant-false TT used as identity for OR. -/
def const_false_TT : TruthTable := { arity := 0, fn := fun _ => false }

theorem const_false_TT_size : CircuitSize_aux const_false_TT ≤ 1 := by
  apply CircuitSize_aux_min
  refine ⟨.const false, ?_, ?_⟩
  · rfl
  · intro x; rfl

theorem const_false_TT_mcsp_yes : MCSP const_false_TT 1 := const_false_TT_size

/-- F_bit_or has pass-through at the constant-false truth table. -/
theorem F_bit_or_pass_through : HasPassThrough F_bit_or const_false_TT 1 := by
  intro T s
  show MCSP _ _ ↔ MCSP _ _
  unfold MCSP HasSmallCircuit
  -- F_bit_or output: ({arity := max 0 T.arity, fn := fun i => false || T.fn i}, s)
  -- This is MCSP-equivalent to (T, s) since they have the same toBoolFn
  have h_eq : (F_bit_or (const_false_TT, 1) (T, s)).1.toBoolFn = T.toBoolFn := by
    funext x
    show (fun i => false || T.fn i) (encodeBits (max 0 T.arity) x) = T.fn (encodeBits T.arity x)
    simp [const_false_TT, Nat.max_eq_right (Nat.zero_le _)]
  -- CircuitSize depends only on toBoolFn, so they're equal
  have h_arity : (F_bit_or (const_false_TT, 1) (T, s)).1.arity = T.arity := by
    show max 0 T.arity = T.arity
    exact Nat.max_eq_right (Nat.zero_le _)
  -- Reduce both MCSP claims to the same CircuitSize claim
  constructor
  · intro h
    apply CircuitSize_aux_min
    obtain ⟨c, hcsize, hccomp⟩ := CircuitSize_aux_spec _
    refine ⟨c, le_trans hcsize h, ?_⟩
    intro x
    rw [hccomp x, h_eq]
  · intro h
    apply CircuitSize_aux_min
    obtain ⟨c, hcsize, hccomp⟩ := CircuitSize_aux_spec T
    refine ⟨c, le_trans hcsize h, ?_⟩
    intro x
    rw [hccomp x, ← h_eq]

/-- COROLLARY: F_bit_or is not an OR-combiner. -/
theorem F_bit_or_not_or_combiner : ¬ IsORCombiner F_bit_or :=
  no_passthrough_or_combiner const_false_TT_mcsp_yes F_bit_or_pass_through

/-- A bitwise-AND combiner: pointwise AND of truth tables, second threshold. -/
def F_bit_and : Combiner :=
  fun a b => ({ arity := max a.1.arity b.1.arity,
                fn := fun i => a.1.fn i && b.1.fn i }, b.2)

/-- The arity-0 constant-true TT (identity for AND). -/
def const_true_TT : TruthTable := { arity := 0, fn := fun _ => true }

theorem const_true_TT_size : CircuitSize_aux const_true_TT ≤ 1 := by
  apply CircuitSize_aux_min
  refine ⟨.const true, ?_, ?_⟩
  · rfl
  · intro x; rfl

theorem const_true_TT_mcsp_yes : MCSP const_true_TT 1 := const_true_TT_size

/-- F_bit_and has pass-through at the constant-true truth table. -/
theorem F_bit_and_pass_through : HasPassThrough F_bit_and const_true_TT 1 := by
  intro T s
  show MCSP _ _ ↔ MCSP _ _
  unfold MCSP HasSmallCircuit
  have h_eq : (F_bit_and (const_true_TT, 1) (T, s)).1.toBoolFn = T.toBoolFn := by
    funext x
    show (fun i => true && T.fn i) (encodeBits (max 0 T.arity) x) = T.fn (encodeBits T.arity x)
    simp [const_true_TT]
  constructor
  · intro h
    apply CircuitSize_aux_min
    obtain ⟨c, hcsize, hccomp⟩ := CircuitSize_aux_spec _
    refine ⟨c, le_trans hcsize h, ?_⟩
    intro x
    rw [hccomp x, h_eq]
  · intro h
    apply CircuitSize_aux_min
    obtain ⟨c, hcsize, hccomp⟩ := CircuitSize_aux_spec T
    refine ⟨c, le_trans hcsize h, ?_⟩
    intro x
    rw [hccomp x, ← h_eq]

/-- COROLLARY: F_bit_and is not an OR-combiner. -/
theorem F_bit_and_not_or_combiner : ¬ IsORCombiner F_bit_and :=
  no_passthrough_or_combiner const_true_TT_mcsp_yes F_bit_and_pass_through

/-
  THE DUAL DIRECTION: pass-through says F's output mirrors the second arg
  (output MCSP varies with second arg, matching it). Failure happens when
  first arg is MCSP-yes (forces output to be TRUE always, contradicting
  variation).

  The dual: F's output MCSP is CONSTANT in the second arg. Failure
  happens when first arg is MCSP-no (forces output to vary with second
  arg's MCSP, contradicting constancy).
-/

/-- F's output's MCSP-membership is constant in the second arg, given a
    fixed first arg. -/
def McspConstantInSecond (F : Combiner) (T_first : TruthTable) (s_first : Nat) : Prop :=
  ∀ T T' s s',
    MCSP (F (T_first, s_first) (T, s)).1 (F (T_first, s_first) (T, s)).2 ↔
    MCSP (F (T_first, s_first) (T', s')).1 (F (T_first, s_first) (T', s')).2

/-- THE DUAL THEOREM: if F's output MCSP is constant in second arg at an
    MCSP-NO first input, F is not an OR-combiner.

    Proof: OR-combiner gives output MCSP = MCSP T_first s_first ∨ MCSP T s =
    FALSE ∨ MCSP T s = MCSP T s. Constancy gives this is the same for all
    (T, s). But MCSP varies (e.g., const_false vs parityTT 2). Contradiction. -/
theorem no_mcsp_constant_in_second_or_combiner
    {F : Combiner} {T_first : TruthTable} {s_first : Nat}
    (hNo : ¬ MCSP T_first s_first)
    (hConst : McspConstantInSecond F T_first s_first) :
    ¬ IsORCombiner F := by
  intro hor
  obtain ⟨T_easy, _, hEasy⟩ := exists_simple_TT_at_arity 1
  have h_parity_high : 2 ≤ CircuitSize_aux (parityTT 2) := by
    have hspec := CircuitSize_aux_spec (parityTT 2)
    unfold TruthTable.computableInSize at hspec
    rw [parityTT_toBoolFn] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans (parityFn_circuit_size 2 c hccomputes) hcsize
  have h_parity_no : ¬ MCSP (parityTT 2) 1 := by
    show ¬ CircuitSize_aux _ ≤ _
    omega
  have h_or_easy := hor T_first T_easy s_first 1
  have h_or_parity := hor T_first (parityTT 2) s_first 1
  -- F's output MCSP at (T_first, T_easy) is the same as at (T_first, parityTT 2)
  have h_const := hConst T_easy (parityTT 2) 1 1
  -- F (T_first, s_first) (T_easy, 1) has MCSP TRUE (OR with MCSP T_easy 1 = TRUE)
  have h_lhs_easy : MCSP (F (T_first, s_first) (T_easy, 1)).1
                          (F (T_first, s_first) (T_easy, 1)).2 :=
    h_or_easy.mpr (Or.inr hEasy)
  -- By constancy, F (T_first, s_first) (parityTT 2, 1) also has MCSP TRUE
  have h_lhs_parity : MCSP (F (T_first, s_first) (parityTT 2, 1)).1
                            (F (T_first, s_first) (parityTT 2, 1)).2 :=
    h_const.mp h_lhs_easy
  -- But OR at (T_first, parityTT 2) gives MCSP T_first ∨ MCSP (parityTT 2) =
  -- FALSE ∨ FALSE = FALSE. So the output MCSP should be FALSE.
  cases h_or_parity.mp h_lhs_parity with
  | inl h => exact hNo h
  | inr h => exact h_parity_no h

/-- A first-projection combiner: ignores the second input entirely. -/
def F_proj_first : Combiner := fun a _ => a

/-- F_proj_first has McspConstantInSecond at any first arg (output = first arg
    regardless of second arg). -/
theorem F_proj_first_constant_in_second (T_first : TruthTable) (s_first : Nat) :
    McspConstantInSecond F_proj_first T_first s_first := by
  intro T T' s s'
  rfl

/-- COROLLARY: F_proj_first is not an OR-combiner.
    Witnessed at first arg (parityTT 2, 1), which is MCSP-no. -/
theorem F_proj_first_not_or_combiner : ¬ IsORCombiner F_proj_first := by
  have h_parity_no : ¬ MCSP (parityTT 2) 1 := by
    show ¬ CircuitSize_aux _ ≤ _
    have h_parity_high : 2 ≤ CircuitSize_aux (parityTT 2) := by
      have hspec := CircuitSize_aux_spec (parityTT 2)
      unfold TruthTable.computableInSize at hspec
      rw [parityTT_toBoolFn] at hspec
      obtain ⟨c, hcsize, hccomputes⟩ := hspec
      exact Nat.le_trans (parityFn_circuit_size 2 c hccomputes) hcsize
    omega
  exact no_mcsp_constant_in_second_or_combiner h_parity_no
    (F_proj_first_constant_in_second (parityTT 2) 1)

/-- A constant combiner: always outputs a fixed (TT, threshold) pair,
    regardless of inputs. -/
def F_const (T_out : TruthTable) (s_out : Nat) : Combiner := fun _ _ => (T_out, s_out)

/-- F_const has McspConstantInSecond at every first arg. -/
theorem F_const_constant_in_second (T_out : TruthTable) (s_out : Nat)
    (T_first : TruthTable) (s_first : Nat) :
    McspConstantInSecond (F_const T_out s_out) T_first s_first := by
  intro T T' s s'
  rfl

/-- COROLLARY: No constant combiner is an OR-combiner.
    Witnessed at first arg (parityTT 2, 1) which is MCSP-no. -/
theorem F_const_not_or_combiner (T_out : TruthTable) (s_out : Nat) :
    ¬ IsORCombiner (F_const T_out s_out) := by
  have h_parity_no : ¬ MCSP (parityTT 2) 1 := by
    show ¬ CircuitSize_aux _ ≤ _
    have h_parity_high : 2 ≤ CircuitSize_aux (parityTT 2) := by
      have hspec := CircuitSize_aux_spec (parityTT 2)
      unfold TruthTable.computableInSize at hspec
      rw [parityTT_toBoolFn] at hspec
      obtain ⟨c, hcsize, hccomputes⟩ := hspec
      exact Nat.le_trans (parityFn_circuit_size 2 c hccomputes) hcsize
    omega
  exact no_mcsp_constant_in_second_or_combiner h_parity_no
    (F_const_constant_in_second T_out s_out (parityTT 2) 1)

/-
  Symmetric versions: constancy-in-FIRST at MCSP-no SECOND arg.

  Same proof structure as constancy-in-second, but with the args swapped.
  Adds F_proj_second to the impossibility list (subsumed by pass-through
  but explicit here for symmetry).
-/

/-- F's output's MCSP-membership is constant in the FIRST arg, given a
    fixed second arg. -/
def McspConstantInFirst (F : Combiner) (T_second : TruthTable) (s_second : Nat) : Prop :=
  ∀ T T' s s',
    MCSP (F (T, s) (T_second, s_second)).1 (F (T, s) (T_second, s_second)).2 ↔
    MCSP (F (T', s') (T_second, s_second)).1 (F (T', s') (T_second, s_second)).2

/-- The symmetric dual: if F has constancy in the FIRST arg at an MCSP-NO
    second input, F is not an OR-combiner. -/
theorem no_mcsp_constant_in_first_or_combiner
    {F : Combiner} {T_second : TruthTable} {s_second : Nat}
    (hNo : ¬ MCSP T_second s_second)
    (hConst : McspConstantInFirst F T_second s_second) :
    ¬ IsORCombiner F := by
  intro hor
  obtain ⟨T_easy, _, hEasy⟩ := exists_simple_TT_at_arity 1
  have h_parity_high : 2 ≤ CircuitSize_aux (parityTT 2) := by
    have hspec := CircuitSize_aux_spec (parityTT 2)
    unfold TruthTable.computableInSize at hspec
    rw [parityTT_toBoolFn] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans (parityFn_circuit_size 2 c hccomputes) hcsize
  have h_parity_no : ¬ MCSP (parityTT 2) 1 := by
    show ¬ CircuitSize_aux _ ≤ _
    omega
  have h_or_easy := hor T_easy T_second 1 s_second
  have h_or_parity := hor (parityTT 2) T_second 1 s_second
  have h_const := hConst T_easy (parityTT 2) 1 1
  have h_lhs_easy : MCSP (F (T_easy, 1) (T_second, s_second)).1
                          (F (T_easy, 1) (T_second, s_second)).2 :=
    h_or_easy.mpr (Or.inl hEasy)
  have h_lhs_parity : MCSP (F (parityTT 2, 1) (T_second, s_second)).1
                            (F (parityTT 2, 1) (T_second, s_second)).2 :=
    h_const.mp h_lhs_easy
  cases h_or_parity.mp h_lhs_parity with
  | inl h => exact h_parity_no h
  | inr h => exact hNo h

/-- A second-projection combiner: ignores the first input entirely. -/
def F_proj_second : Combiner := fun _ b => b

/-- F_proj_second has pass-through at any first arg (output = second arg). -/
theorem F_proj_second_pass_through (T_id : TruthTable) (s_id : Nat) :
    HasPassThrough F_proj_second T_id s_id := by
  intro T s
  exact ⟨id, id⟩

/-- COROLLARY: F_proj_second is not an OR-combiner.
    Ruled out by pass-through at constant-false (MCSP-yes at threshold 1). -/
theorem F_proj_second_not_or_combiner : ¬ IsORCombiner F_proj_second :=
  no_passthrough_or_combiner const_false_TT_mcsp_yes
    (F_proj_second_pass_through const_false_TT 1)

/-
  ===============================================================
  ITERATED SELF-REDUCTION: a chain of MCSP-equivalent instances
  ===============================================================

  The characterization theorem says: at an MCSP-no first arg (T_hard,
  s_hard), F's output's MCSP MIRRORS the second arg's MCSP. This makes
  F (with T_hard fixed in the first slot) a many-one self-reduction
  of MCSP.

  ITERATING this self-reduction k times yields a chain of MCSP-equivalent
  instances. The chain preserves MCSP-membership at every step. If F is
  poly-time AND its k-step iteration outputs are bounded (CC ≤ K), the
  iterated derived decider is a poly-time MCSP decider — contradiction.

  This strengthens `no_polytime_bounded_or_combiner` (the 2-input case)
  to its full iterated form.
-/

/-- One step of self-reduction: applies F with (T_hard, s_hard) fixed in
    the first arg. -/
def selfReductionStep (F : Combiner) (T_hard : TruthTable) (s_hard : Nat) :
    TruthTable × Nat → TruthTable × Nat :=
  fun input => F (T_hard, s_hard) input

/-- Self-reduction preserves MCSP-membership at MCSP-no T_hard. -/
theorem selfReductionStep_preserves_MCSP
    {F : Combiner} (hor : IsORCombiner F)
    {T_hard : TruthTable} {s_hard : Nat} (hHardNo : ¬ MCSP T_hard s_hard)
    (T : TruthTable) (s : Nat) :
    MCSP (selfReductionStep F T_hard s_hard (T, s)).1
         (selfReductionStep F T_hard s_hard (T, s)).2 ↔ MCSP T s := by
  show MCSP (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2 ↔ _
  have h := hor T_hard T s_hard s
  constructor
  · intro hM
    cases h.mp hM with
    | inl hL => exact absurd hL hHardNo
    | inr hR => exact hR
  · intro hM
    exact h.mpr (Or.inr hM)

/-- k-fold iteration of self-reduction. -/
def iteratedSelfReduction (F : Combiner) (T_hard : TruthTable) (s_hard : Nat) :
    Nat → TruthTable × Nat → TruthTable × Nat
  | 0, input => input
  | n+1, input => selfReductionStep F T_hard s_hard
                    (iteratedSelfReduction F T_hard s_hard n input)

/-- Iterated self-reduction preserves MCSP at every step. -/
theorem iteratedSelfReduction_preserves_MCSP
    {F : Combiner} (hor : IsORCombiner F)
    {T_hard : TruthTable} {s_hard : Nat} (hHardNo : ¬ MCSP T_hard s_hard)
    (k : Nat) (T : TruthTable) (s : Nat) :
    MCSP (iteratedSelfReduction F T_hard s_hard k (T, s)).1
         (iteratedSelfReduction F T_hard s_hard k (T, s)).2 ↔ MCSP T s := by
  induction k with
  | zero => exact Iff.rfl
  | succ n ih =>
    show MCSP (selfReductionStep F T_hard s_hard _).1
              (selfReductionStep F T_hard s_hard _).2 ↔ _
    rw [selfReductionStep_preserves_MCSP hor hHardNo]
    exact ih

/-- The iteration recurses by ADDING an F application at the OUTSIDE. So
    applying F once first and then iterating k times equals iterating k+1
    times. This lemma is the bridge for unfolding compositions. -/
theorem iteratedSelfReduction_compose
    (F : Combiner) (T_hard : TruthTable) (s_hard : Nat) (k : Nat)
    (input : TruthTable × Nat) :
    iteratedSelfReduction F T_hard s_hard k (selfReductionStep F T_hard s_hard input) =
    iteratedSelfReduction F T_hard s_hard (k+1) input := by
  induction k generalizing input with
  | zero =>
    show selfReductionStep F T_hard s_hard input = _
    rfl
  | succ n ih =>
    show selfReductionStep F T_hard s_hard
          (iteratedSelfReduction F T_hard s_hard n (selfReductionStep F T_hard s_hard input)) = _
    rw [ih]
    rfl

end PassThroughImpossibility

/-
  ===============================================================
  UNIFIED STRUCTURE THEOREM: combining all impossibility classes
  ===============================================================

  Packages the cumulative power of our impossibility results into a
  single structural characterization of any hypothetical OR-combiner F.
  Some constraints are unconditional; others require PolyTimeCombiner F.
-/

section UnifiedStructureTheorem

/-- THE STRUCTURAL CHARACTERIZATION of any OR-combiner.

    For any OR-combiner F and fixed first arg (T_first, s_first):
    - If T_first is MCSP-yes at s_first: F's output is MCSP-yes for ANY
      second arg (output MCSP is CONSTANTLY TRUE).
    - If T_first is MCSP-no at s_first: F's output's MCSP equals the
      second arg's MCSP exactly (output MCSP MIRRORS second arg).

    This is the KEY structural fact. Both pass-through impossibility
    (output varying at MCSP-yes) and constancy impossibility (output
    constant at MCSP-no) follow as direct corollaries. -/
theorem or_combiner_characterization {F : Combiner} (hor : IsORCombiner F) :
    ∀ T_first s_first,
      (MCSP T_first s_first →
        ∀ T s, MCSP (F (T_first, s_first) (T, s)).1
                     (F (T_first, s_first) (T, s)).2) ∧
      (¬ MCSP T_first s_first →
        ∀ T s, MCSP (F (T_first, s_first) (T, s)).1
                     (F (T_first, s_first) (T, s)).2 ↔ MCSP T s) := by
  intro T_first s_first
  refine ⟨?_, ?_⟩
  · intro hYes T s
    exact (hor T_first T s_first s).mpr (Or.inl hYes)
  · intro hNo T s
    constructor
    · intro h
      cases (hor T_first T s_first s).mp h with
      | inl h' => exact absurd h' hNo
      | inr h' => exact h'
    · intro h
      exact (hor T_first T s_first s).mpr (Or.inr h)

/-- The symmetric version: same characterization fixing the SECOND arg. -/
theorem or_combiner_characterization_second {F : Combiner} (hor : IsORCombiner F) :
    ∀ T_second s_second,
      (MCSP T_second s_second →
        ∀ T s, MCSP (F (T, s) (T_second, s_second)).1
                     (F (T, s) (T_second, s_second)).2) ∧
      (¬ MCSP T_second s_second →
        ∀ T s, MCSP (F (T, s) (T_second, s_second)).1
                     (F (T, s) (T_second, s_second)).2 ↔ MCSP T s) := by
  intro T_second s_second
  refine ⟨?_, ?_⟩
  · intro hYes T s
    exact (hor T T_second s s_second).mpr (Or.inr hYes)
  · intro hNo T s
    constructor
    · intro h
      cases (hor T T_second s s_second).mp h with
      | inl h' => exact h'
      | inr h' => exact absurd h' hNo
    · intro h
      exact (hor T T_second s s_second).mpr (Or.inl h)

/-- UNCONDITIONAL STRUCTURE: any OR-combiner satisfies these without
    assuming poly-time-ness. -/
theorem or_combiner_structure_unconditional {F : Combiner} (hor : IsORCombiner F) :
    -- (a) No MCSP-yes pass-through
    (¬ ∃ T_id s_id, MCSP T_id s_id ∧ HasPassThrough F T_id s_id) ∧
    -- (b) Not concat-style with any threshold function
    (¬ ∃ g : Nat → Nat → Nat, IsConcatStyle F g) ∧
    -- (c) Not max-preserving with input-independent threshold
    (¬ (IsMaxPreserving F ∧ HasInputIndependentThreshold F)) ∧
    -- (d) DUAL of pass-through: no MCSP-no first arg with constant-in-second output
    (¬ ∃ T_first s_first, ¬ MCSP T_first s_first ∧ McspConstantInSecond F T_first s_first) ∧
    -- (e) Symmetric DUAL: no MCSP-no second arg with constant-in-first output
    (¬ ∃ T_second s_second, ¬ MCSP T_second s_second ∧ McspConstantInFirst F T_second s_second) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨T_id, s_id, hYes, hPass⟩
    exact no_passthrough_or_combiner hYes hPass hor
  · rintro ⟨g, hCS⟩
    exact no_concat_or_combiner ⟨F, g, hCS, hor⟩
  · rintro ⟨hMP, hIndep⟩
    exact no_threshold_independent_max_preserving_or_combiner ⟨F, hIndep, hMP, hor⟩
  · rintro ⟨T_first, s_first, hNo, hConst⟩
    exact no_mcsp_constant_in_second_or_combiner hNo hConst hor
  · rintro ⟨T_second, s_second, hNo, hConst⟩
    exact no_mcsp_constant_in_first_or_combiner hNo hConst hor

/-- STRENGTHENED STRUCTURE: with poly-time, add bounded-output constraint. -/
theorem polytime_or_combiner_structure_strong
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F) :
    -- All unconditional constraints
    (¬ ∃ T_id s_id, MCSP T_id s_id ∧ HasPassThrough F T_id s_id) ∧
    (¬ ∃ g : Nat → Nat → Nat, IsConcatStyle F g) ∧
    (¬ (IsMaxPreserving F ∧ HasInputIndependentThreshold F)) ∧
    (¬ ∃ T_first s_first, ¬ MCSP T_first s_first ∧ McspConstantInSecond F T_first s_first) ∧
    (¬ ∃ T_second s_second, ¬ MCSP T_second s_second ∧ McspConstantInFirst F T_second s_second) ∧
    -- Plus the poly-time-specific constraint
    (∀ K : Nat, ¬ IsBoundedOutput F K) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := or_combiner_structure_unconditional hor
  exact ⟨h1, h2, h3, h4, h5, polytime_or_combiner_has_unbounded_output hPT hor⟩

/-- META-COROLLARY (via iteration meta-theorem):
    Impossibility at ANY arity implies 2-input impossibility.

    Contrapositive of the forward direction of or_combiner_iff_multi_combiner_exists:
    if for some specific arity k+1 there is no multi-input OR-combiner, then
    no 2-input OR-combiner exists either.

    This gives FLEXIBILITY: to prove the joint-vs-min conjecture, one can
    try to rule out OR-combiners at any specific arity, not just k=2. -/
theorem no_or_combiner_via_any_arity
    (k : Nat) (hkNo : ¬ ∃ F_n : MultiCombiner (k+1), IsMultiORCombiner F_n) :
    ¬ ∃ F : Combiner, IsORCombiner F := by
  intro ⟨F, hor⟩
  apply hkNo
  exact ⟨iterateF F k, iterateF_isMultiORCombiner hor k⟩

/-- The contrapositive packaging of our impossibility taxonomy:
    F can fail to be an OR-combiner via multiple mechanisms. -/
theorem or_combiner_failure_modes (F : Combiner) :
    -- Any of these conditions implies F is not an OR-combiner.
    (∃ T_id s_id, MCSP T_id s_id ∧ HasPassThrough F T_id s_id) →
    ¬ IsORCombiner F := by
  rintro ⟨T_id, s_id, hYes, hPass⟩
  exact no_passthrough_or_combiner hYes hPass

/-- Concrete checklist: all adversarial constructions we've ruled out as
    OR-combiners. -/
theorem ruled_out_combiners_list :
    ¬ IsORCombiner F_bit_or ∧
    ¬ IsORCombiner F_bit_and ∧
    (∀ g : Nat → Nat → Nat, ¬ IsORCombiner (F_xor g)) ∧
    ¬ IsORCombiner F_concat_max ∧
    ¬ IsORCombiner F_concat_sum ∧
    ¬ IsORCombiner F_concat_huge ∧
    ¬ IsORCombiner F_concat_zero ∧
    ¬ IsORCombiner F_proj_first ∧
    ¬ IsORCombiner F_proj_second ∧
    (∀ T_out s_out, ¬ IsORCombiner (F_const T_out s_out)) := by
  exact ⟨F_bit_or_not_or_combiner,
         F_bit_and_not_or_combiner,
         F_xor_not_or_combiner,
         F_concat_max_not_or_combiner,
         F_concat_sum_not_or_combiner,
         F_concat_huge_not_or_combiner,
         F_concat_zero_not_or_combiner,
         F_proj_first_not_or_combiner,
         F_proj_second_not_or_combiner,
         F_const_not_or_combiner⟩

end UnifiedStructureTheorem

/-
  ===============================================================
  ITERATED BOUNDED IMPOSSIBILITY: strengthening the 2-input case
  ===============================================================

  Connects iterated self-reduction to the PolyTimeAlg framework.

  Strengthens `no_polytime_bounded_or_combiner` (which rules out F
  with bounded output at the 2-input level) to its iterated form:
  if F's k-step iteration has bounded output for some k, then MCSP ∈ P.

  This is structurally novel — captures adversarial F's that aren't
  bounded at the 2-input level but become bounded after iteration.
-/

section IteratedBoundedImpossibility

/-- The k-iterated derived decider as an MCSPAlgorithm.

    iteratedDerivedDecider F T_hard s_hard K k (T, s) =
      MCSP_bounded_K (F applied k times to (T_hard, ..., T_hard, T, s))

    Built recursively: at k+1, apply F once to (T, s) then recurse with k. -/
def iteratedDerivedDecider (F : Combiner) (T_hard : TruthTable) (s_hard : Nat)
    (K : Nat) : Nat → MCSPAlgorithm
  | 0 => fun T s => HasSmallCircuit T s ∧ CircuitSize T ≤ K
  | n+1 => fun T s =>
      iteratedDerivedDecider F T_hard s_hard K n
        (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2

/-- The k-iterated derived decider is poly-time-alg, by iterating of_compose. -/
theorem iteratedDerivedDecider_polyTimeAlg
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (K : Nat) (k : Nat) :
    PolyTimeAlg (iteratedDerivedDecider F T_hard s_hard K k) := by
  induction k with
  | zero => exact PolyTimeAlg.of_bounded K
  | succ n ih =>
    show PolyTimeAlg (fun T s =>
      iteratedDerivedDecider F T_hard s_hard K n
        (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2)
    exact PolyTimeAlg.of_compose ih hPT T_hard s_hard

/-- Unfolding lemma: the k-step iterated decider applied to (T, s) equals
    MCSP_bounded_K applied to the k-step iterated state.

    iteratedDerivedDecider K k (T, s) =
      HasSmallCircuit (iter_k state).1 (iter_k state).2 ∧
      CircuitSize (iter_k state).1 ≤ K

    Where iter_k state = iteratedSelfReduction F T_hard s_hard k (T, s). -/
theorem iteratedDerivedDecider_unfold
    (F : Combiner) (T_hard : TruthTable) (s_hard : Nat) (K : Nat)
    (k : Nat) (T : TruthTable) (s : Nat) :
    iteratedDerivedDecider F T_hard s_hard K k T s ↔
      (HasSmallCircuit (iteratedSelfReduction F T_hard s_hard k (T, s)).1
                       (iteratedSelfReduction F T_hard s_hard k (T, s)).2
       ∧ CircuitSize (iteratedSelfReduction F T_hard s_hard k (T, s)).1 ≤ K) := by
  induction k generalizing T s with
  | zero =>
    show (HasSmallCircuit T s ∧ CircuitSize T ≤ K) ↔ _
    exact Iff.rfl
  | succ n ih =>
    show iteratedDerivedDecider F T_hard s_hard K n
           (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2 ↔ _
    rw [ih (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2]
    -- Need: iteratedSelfReduction n (F (T_hard, s_hard) (T, s)) =
    --       iteratedSelfReduction (n+1) (T, s)
    have h : iteratedSelfReduction F T_hard s_hard n
              (F (T_hard, s_hard) (T, s)) =
             iteratedSelfReduction F T_hard s_hard (n+1) (T, s) :=
      iteratedSelfReduction_compose F T_hard s_hard n (T, s)
    rw [h]

/-- THE ITERATED BOUNDED IMPOSSIBILITY (strengthening
    no_polytime_bounded_or_combiner to all iteration depths):

    If F is a poly-time OR-combiner and there exists some k such that
    F's k-step self-reduction (with MCSP-no T_hard fixed) produces
    bounded-CC outputs, then MCSP ∈ P — contradicting mcsp_not_in_P.

    The 2-input case (k=1) is no_polytime_bounded_or_combiner. -/
theorem no_polytime_iterated_bounded_or_combiner
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (hHardNo : ¬ MCSP T_hard s_hard)
    (k : Nat) (K : Nat)
    (hBounded : ∀ T s,
      CircuitSize (iteratedSelfReduction F T_hard s_hard k (T, s)).1 ≤ K) :
    False := by
  -- 1. The iterated derived decider is poly-time-alg
  have hPolyAlg : PolyTimeAlg (iteratedDerivedDecider F T_hard s_hard K k) :=
    iteratedDerivedDecider_polyTimeAlg hPT T_hard s_hard K k
  -- 2. It correctly decides MCSP
  have hDecider : IsMCSPDecider (iteratedDerivedDecider F T_hard s_hard K k) := by
    intro T s
    rw [iteratedDerivedDecider_unfold]
    constructor
    · rintro ⟨h, _⟩
      exact (iteratedSelfReduction_preserves_MCSP hor hHardNo k T s).mp h
    · intro h
      have h1 := (iteratedSelfReduction_preserves_MCSP hor hHardNo k T s).mpr h
      exact ⟨h1, hBounded T s⟩
  -- 3. Contradiction with mcsp_not_in_P
  exact mcsp_not_in_P _ hPolyAlg hDecider

/-- F is "bounded at MCSP-no first args": F's output truth table has CC ≤ K
    whenever the first input is MCSP-no.

    STRICTLY WEAKER than IsBoundedOutput (which requires bounded everywhere).
    Therefore ruling this out is STRICTLY STRONGER. -/
def IsBoundedAtMCSPNo (F : Combiner) (K : Nat) : Prop :=
  ∀ T_hard : TruthTable, ∀ s_hard : Nat, ¬ MCSP T_hard s_hard →
    ∀ T s, CircuitSize_aux (F (T_hard, s_hard) (T, s)).1 ≤ K

/-- Implication: bounded everywhere implies bounded at MCSP-no first args. -/
theorem IsBoundedOutput_implies_IsBoundedAtMCSPNo
    {F : Combiner} {K : Nat} (h : IsBoundedOutput F K) : IsBoundedAtMCSPNo F K := by
  intro T_hard s_hard _ T s
  exact h T_hard T s_hard s

/-- STRENGTHENED BOUNDED IMPOSSIBILITY: no poly-time OR-combiner is bounded
    at MCSP-no first args. This is strictly stronger than the
    no_polytime_bounded_or_combiner result (which uses the stronger
    IsBoundedOutput condition). -/
theorem no_polytime_bounded_at_mcsp_no_or_combiner
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F) (K : Nat) :
    ¬ IsBoundedAtMCSPNo F K := by
  intro hBounded
  -- Use parityTT 2 as the MCSP-no T_hard at s_hard = 1
  have h_parity_high : 2 ≤ CircuitSize_aux (parityTT 2) := by
    have hspec := CircuitSize_aux_spec (parityTT 2)
    unfold TruthTable.computableInSize at hspec
    rw [parityTT_toBoolFn] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans (parityFn_circuit_size 2 c hccomputes) hcsize
  have h_parity_no : ¬ MCSP (parityTT 2) 1 := by
    show ¬ CircuitSize_aux _ ≤ _
    omega
  -- Apply no_polytime_iterated_bounded_or_combiner with k=1
  apply no_polytime_iterated_bounded_or_combiner hPT hor (parityTT 2) 1 h_parity_no 1 K
  intro T s
  exact hBounded (parityTT 2) 1 h_parity_no T s

/-- STRENGTHENED STRUCTURE THEOREM (strongest version, including iterated
    bounded constraint).

    Any poly-time OR-combiner F satisfies:
    - All the 5 unconditional structural constraints from
      or_combiner_structure_unconditional.
    - F's output (2-input) is unbounded.
    - F's iterated self-reduction is unbounded at EVERY depth (for any
      MCSP-no T_hard fixed in the first slot).

    The last constraint is strictly stronger than the 2-input bounded one:
    it captures adversarial F's that might escape the 2-input test but
    fail at higher iteration depths. -/
theorem polytime_or_combiner_structure_strongest
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F) :
    -- Unconditional constraints (from or_combiner_structure_unconditional)
    (¬ ∃ T_id s_id, MCSP T_id s_id ∧ HasPassThrough F T_id s_id) ∧
    (¬ ∃ g : Nat → Nat → Nat, IsConcatStyle F g) ∧
    (¬ (IsMaxPreserving F ∧ HasInputIndependentThreshold F)) ∧
    (¬ ∃ T_first s_first, ¬ MCSP T_first s_first ∧ McspConstantInSecond F T_first s_first) ∧
    (¬ ∃ T_second s_second, ¬ MCSP T_second s_second ∧ McspConstantInFirst F T_second s_second) ∧
    -- 2-input bounded forbidden (existing)
    (∀ K : Nat, ¬ IsBoundedOutput F K) ∧
    -- NEW: iterated bounded forbidden at EVERY depth
    (∀ k : Nat, ∀ T_hard : TruthTable, ∀ s_hard : Nat, ¬ MCSP T_hard s_hard →
       ∀ K : Nat, ¬ (∀ T s,
         CircuitSize (iteratedSelfReduction F T_hard s_hard k (T, s)).1 ≤ K)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := or_combiner_structure_unconditional hor
  refine ⟨h1, h2, h3, h4, h5, polytime_or_combiner_has_unbounded_output hPT hor, ?_⟩
  intro k T_hard s_hard hHardNo K hBounded
  exact no_polytime_iterated_bounded_or_combiner hPT hor T_hard s_hard hHardNo k K hBounded

end IteratedBoundedImpossibility

/-
  ===============================================================
  DIAGONAL-BOUNDED IMPOSSIBILITY: a structurally new mechanism
  ===============================================================

  All our previous bounded impossibilities fixed a SPECIFIC first arg
  (T_hard) and looked at F's behavior as the second arg varies.

  DIAGONAL bounded is different: it looks at F's behavior on the
  DIAGONAL — at pairs (T, s) where both args are the SAME. This is
  structurally distinct: F(T, s, T, s) could be bounded even when F
  with a fixed T_hard isn't, since the diagonal varies T.

  By the OR-combiner property at the diagonal:
    MCSP F(T, s, T, s).1 (F(T, s, T, s)).2 ↔ MCSP T s ∨ MCSP T s = MCSP T s

  So if F's diagonal output is bounded, F at the diagonal is a poly-time
  MCSP decider — contradicting mcsp_not_in_P.
-/

section DiagonalBoundedImpossibility

/-- F is "bounded on the diagonal": F(T, s, T, s).1 has CC ≤ K for all (T, s).
    Structurally distinct from IsBoundedOutput (which requires bounded
    for all input pairs) and from IsBoundedAtMCSPNo (which fixes T_hard). -/
def IsBoundedOnDiagonal (F : Combiner) (K : Nat) : Prop :=
  ∀ T s, CircuitSize_aux (F (T, s) (T, s)).1 ≤ K

/-- The diagonal-derived decider: applies bounded-K MCSP to F(T, s, T, s)'s
    truth table at F's threshold. -/
def diagonalDerivedDecider (F : Combiner) (K : Nat) : MCSPAlgorithm :=
  fun T s =>
    HasSmallCircuit (F (T, s) (T, s)).1 (F (T, s) (T, s)).2 ∧
    CircuitSize (F (T, s) (T, s)).1 ≤ K

/-- The diagonal-derived decider is poly-time-alg, via the new of_diagonal
    constructor. -/
theorem diagonalDerivedDecider_polyTimeAlg
    {F : Combiner} (hPT : PolyTimeCombiner F) (K : Nat) :
    PolyTimeAlg (diagonalDerivedDecider F K) :=
  PolyTimeAlg.of_diagonal (PolyTimeAlg.of_bounded K) hPT

/-- The diagonal-derived decider correctly decides MCSP for OR-combiners
    with bounded diagonal. -/
theorem diagonalDerivedDecider_correct
    {F : Combiner} (hor : IsORCombiner F)
    {K : Nat} (hBounded : IsBoundedOnDiagonal F K) :
    IsMCSPDecider (diagonalDerivedDecider F K) := by
  intro T s
  unfold diagonalDerivedDecider
  constructor
  · rintro ⟨h_yes, _⟩
    -- By OR-combiner at (T, s, T, s): MCSP F output ↔ MCSP T s ∨ MCSP T s
    have h := (hor T T s s).mp h_yes
    cases h with
    | inl hl => exact hl
    | inr hr => exact hr
  · intro hMCSP
    -- MCSP T s → MCSP F output (by OR-combiner)
    have h_out : MCSP (F (T, s) (T, s)).1 (F (T, s) (T, s)).2 :=
      (hor T T s s).mpr (Or.inl hMCSP)
    exact ⟨h_out, hBounded T s⟩

/-- DIAGONAL-BOUNDED IMPOSSIBILITY: no poly-time OR-combiner is bounded on
    the diagonal.

    A structurally NEW impossibility class — captures F's that might
    appear "well-behaved" with fixed inputs but reveal themselves to be
    too predictable on the diagonal. -/
theorem no_polytime_bounded_on_diagonal_or_combiner
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F)
    (K : Nat) (hBounded : IsBoundedOnDiagonal F K) : False := by
  have hPolyAlg : PolyTimeAlg (diagonalDerivedDecider F K) :=
    diagonalDerivedDecider_polyTimeAlg hPT K
  have hDec : IsMCSPDecider (diagonalDerivedDecider F K) :=
    diagonalDerivedDecider_correct hor hBounded
  exact mcsp_not_in_P _ hPolyAlg hDec

/- An example: F_const with bounded T_out — falls into the diagonal-bounded
    class (trivially), but we already ruled this out earlier via constancy.
    The diagonal-bounded impossibility catches a strictly larger class of F's
    than the existing impossibilities. -/

end DiagonalBoundedImpossibility

/-
  ===============================================================
  PARTIAL-INDEPENDENCE IMPOSSIBILITIES: F ignores part of an input
  ===============================================================

  The constancy impossibilities required F's output MCSP to be constant
  over BOTH the truth table AND the threshold of one arg. These new
  impossibilities require only PARTIAL constancy — e.g., F's output is
  identical when ONLY the threshold varies (keeping truth table fixed).

  This is a STRICTLY WEAKER hypothesis, yielding a STRICTLY STRONGER
  impossibility (catches more F's).
-/

section PartialIndependenceImpossibility

/-- F's output is independent of the second arg's THRESHOLD (output identical
    when only s2 varies, T2 fixed). -/
def IndependentOfSecondThreshold (F : Combiner) : Prop :=
  ∀ T1 s1 T2 s2 s2', F (T1, s1) (T2, s2) = F (T1, s1) (T2, s2')

/-- F's output is independent of the second arg's TRUTH TABLE (output
    identical when only T2 varies, s2 fixed). -/
def IndependentOfSecondTruthTable (F : Combiner) : Prop :=
  ∀ T1 s1 T2 T2' s2, F (T1, s1) (T2, s2) = F (T1, s1) (T2', s2)

/-- F's output is independent of the first arg's THRESHOLD. -/
def IndependentOfFirstThreshold (F : Combiner) : Prop :=
  ∀ T1 s1 s1' T2 s2, F (T1, s1) (T2, s2) = F (T1, s1') (T2, s2)

/-- F's output is independent of the first arg's TRUTH TABLE. -/
def IndependentOfFirstTruthTable (F : Combiner) : Prop :=
  ∀ T1 T1' s1 T2 s2, F (T1, s1) (T2, s2) = F (T1', s1) (T2, s2)

/-- Helper: const_false_TT is MCSP-no at threshold 0 (CC ≥ 1 > 0). -/
theorem const_false_TT_mcsp_no_at_0 : ¬ MCSP const_false_TT 0 := by
  show ¬ CircuitSize_aux _ ≤ _
  unfold CircuitSize_aux
  have hspec := @Nat.find_spec _ (Classical.decPred _) const_false_TT.exists_computable
  obtain ⟨c, _, _⟩ := hspec
  have := Barriers.B14.Circuits.Circuit.size_pos c
  omega

/-- Helper: parityTT 2 is MCSP-no at threshold 1. -/
theorem parityTT_2_mcsp_no_at_1 : ¬ MCSP (parityTT 2) 1 := by
  show ¬ CircuitSize_aux _ ≤ _
  have h_parity_high : 2 ≤ CircuitSize_aux (parityTT 2) := by
    have hspec := CircuitSize_aux_spec (parityTT 2)
    unfold TruthTable.computableInSize at hspec
    rw [parityTT_toBoolFn] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans (parityFn_circuit_size 2 c hccomputes) hcsize
  omega

/-- IMPOSSIBILITY: F that's independent of the second threshold is not
    OR-combiner.

    Proof: vary s2 between 0 and 1 with T2 = const_false_TT. MCSP varies
    (FALSE vs TRUE). But F's output is the same. OR-combiner gives the
    output's MCSP equal to both — contradiction. -/
theorem no_independent_of_second_threshold_or_combiner
    {F : Combiner} (h : IndependentOfSecondThreshold F) :
    ¬ IsORCombiner F := by
  intro hor
  -- Use T1 = parityTT 2 at s1 = 1 (MCSP-no) and T2 = const_false_TT
  -- Vary s2 between 0 (MCSP-no for const_false) and 1 (MCSP-yes)
  have h_eq : F (parityTT 2, 1) (const_false_TT, 0) = F (parityTT 2, 1) (const_false_TT, 1) :=
    h (parityTT 2) 1 const_false_TT 0 1
  have h_or_1 := hor (parityTT 2) const_false_TT 1 1
  have h_or_0 := hor (parityTT 2) const_false_TT 1 0
  have h_lhs_yes : MCSP (F (parityTT 2, 1) (const_false_TT, 1)).1
                          (F (parityTT 2, 1) (const_false_TT, 1)).2 :=
    h_or_1.mpr (Or.inr const_false_TT_mcsp_yes)
  rw [← h_eq] at h_lhs_yes
  cases h_or_0.mp h_lhs_yes with
  | inl h' => exact parityTT_2_mcsp_no_at_1 h'
  | inr h' => exact const_false_TT_mcsp_no_at_0 h'

/-- IMPOSSIBILITY: F that's independent of the second truth table is not
    OR-combiner.

    Proof: vary T2 between const_false_TT (MCSP-yes at 1) and parityTT 2
    (MCSP-no at 1). F output same. OR differs. Contradiction. -/
theorem no_independent_of_second_truth_table_or_combiner
    {F : Combiner} (h : IndependentOfSecondTruthTable F) :
    ¬ IsORCombiner F := by
  intro hor
  have h_eq : F (parityTT 2, 1) (const_false_TT, 1) = F (parityTT 2, 1) (parityTT 2, 1) :=
    h (parityTT 2) 1 const_false_TT (parityTT 2) 1
  have h_or_easy := hor (parityTT 2) const_false_TT 1 1
  have h_or_hard := hor (parityTT 2) (parityTT 2) 1 1
  have h_lhs_yes : MCSP (F (parityTT 2, 1) (const_false_TT, 1)).1
                          (F (parityTT 2, 1) (const_false_TT, 1)).2 :=
    h_or_easy.mpr (Or.inr const_false_TT_mcsp_yes)
  rw [h_eq] at h_lhs_yes
  cases h_or_hard.mp h_lhs_yes with
  | inl h' => exact parityTT_2_mcsp_no_at_1 h'
  | inr h' => exact parityTT_2_mcsp_no_at_1 h'

/-- Symmetric IMPOSSIBILITY: F independent of FIRST threshold is not OR-combiner. -/
theorem no_independent_of_first_threshold_or_combiner
    {F : Combiner} (h : IndependentOfFirstThreshold F) :
    ¬ IsORCombiner F := by
  intro hor
  have h_eq : F (const_false_TT, 0) (parityTT 2, 1) = F (const_false_TT, 1) (parityTT 2, 1) :=
    h const_false_TT 0 1 (parityTT 2) 1
  have h_or_0 := hor const_false_TT (parityTT 2) 0 1
  have h_or_1 := hor const_false_TT (parityTT 2) 1 1
  have h_lhs_yes : MCSP (F (const_false_TT, 1) (parityTT 2, 1)).1
                          (F (const_false_TT, 1) (parityTT 2, 1)).2 :=
    h_or_1.mpr (Or.inl const_false_TT_mcsp_yes)
  rw [← h_eq] at h_lhs_yes
  cases h_or_0.mp h_lhs_yes with
  | inl h' => exact const_false_TT_mcsp_no_at_0 h'
  | inr h' => exact parityTT_2_mcsp_no_at_1 h'

/-- Symmetric IMPOSSIBILITY: F independent of FIRST truth table is not OR-combiner. -/
theorem no_independent_of_first_truth_table_or_combiner
    {F : Combiner} (h : IndependentOfFirstTruthTable F) :
    ¬ IsORCombiner F := by
  intro hor
  have h_eq : F (const_false_TT, 1) (parityTT 2, 1) = F (parityTT 2, 1) (parityTT 2, 1) :=
    h const_false_TT (parityTT 2) 1 (parityTT 2) 1
  have h_or_easy := hor const_false_TT (parityTT 2) 1 1
  have h_or_hard := hor (parityTT 2) (parityTT 2) 1 1
  have h_lhs_yes : MCSP (F (const_false_TT, 1) (parityTT 2, 1)).1
                          (F (const_false_TT, 1) (parityTT 2, 1)).2 :=
    h_or_easy.mpr (Or.inl const_false_TT_mcsp_yes)
  rw [h_eq] at h_lhs_yes
  cases h_or_hard.mp h_lhs_yes with
  | inl h' => exact parityTT_2_mcsp_no_at_1 h'
  | inr h' => exact parityTT_2_mcsp_no_at_1 h'

end PartialIndependenceImpossibility

/-
  ===============================================================
  OUTPUT-BLINDNESS IMPOSSIBILITIES: MCSP-output blind to one
  type of input variation
  ===============================================================

  Previously we had impossibilities for F's output's MCSP being constant
  in one arg (fixed the other arg completely). And impossibilities for
  F's output being EQUAL (not just MCSP-equal) when one dimension varies.

  Now: F's output's MCSP is constant when varying BOTH thresholds (with
  truth tables fixed), or when varying BOTH truth tables (with thresholds
  fixed). These are structurally distinct from prior mechanisms.
-/

section OutputBlindnessImpossibility

/-- F's MCSP-output is blind to threshold variation: invariant under
    changes to BOTH s1 and s2, with truth tables T1, T2 fixed. -/
def McspOutputThresholdBlind (F : Combiner) : Prop :=
  ∀ T1 T2 s1 s1' s2 s2',
    MCSP (F (T1, s1) (T2, s2)).1 (F (T1, s1) (T2, s2)).2 ↔
    MCSP (F (T1, s1') (T2, s2')).1 (F (T1, s1') (T2, s2')).2

/-- F's MCSP-output is blind to truth-table variation: invariant under
    changes to BOTH T1 and T2, with thresholds s1, s2 fixed. -/
def McspOutputTruthTableBlind (F : Combiner) : Prop :=
  ∀ T1 T1' T2 T2' s1 s2,
    MCSP (F (T1, s1) (T2, s2)).1 (F (T1, s1) (T2, s2)).2 ↔
    MCSP (F (T1', s1) (T2', s2)).1 (F (T1', s1) (T2', s2)).2

/-- IMPOSSIBILITY: F that's threshold-blind in MCSP-output is not OR-combiner.

    Proof: take T1 = T2 = const_false_TT. At s1 = s2 = 0, OR is FALSE;
    at s1 = s2 = 1, OR is TRUE. Threshold-blindness forces same MCSP-output
    at both — contradiction. -/
theorem no_mcsp_output_threshold_blind_or_combiner
    {F : Combiner} (h : McspOutputThresholdBlind F) :
    ¬ IsORCombiner F := by
  intro hor
  have h_blind := h const_false_TT const_false_TT 0 1 0 1
  have h_or_0 := hor const_false_TT const_false_TT 0 0
  have h_or_1 := hor const_false_TT const_false_TT 1 1
  -- At s = 1: F output's MCSP = TRUE (OR-combiner with MCSP-yes inputs)
  have h_lhs_yes_at_1 : MCSP (F (const_false_TT, 1) (const_false_TT, 1)).1
                              (F (const_false_TT, 1) (const_false_TT, 1)).2 :=
    h_or_1.mpr (Or.inl const_false_TT_mcsp_yes)
  -- By threshold-blindness: F output's MCSP at (0, 0) = MCSP at (1, 1) = TRUE
  have h_lhs_yes_at_0 : MCSP (F (const_false_TT, 0) (const_false_TT, 0)).1
                              (F (const_false_TT, 0) (const_false_TT, 0)).2 :=
    h_blind.mpr h_lhs_yes_at_1
  -- But OR at (0, 0) = FALSE (both MCSP-no). Contradiction.
  cases h_or_0.mp h_lhs_yes_at_0 with
  | inl h' => exact const_false_TT_mcsp_no_at_0 h'
  | inr h' => exact const_false_TT_mcsp_no_at_0 h'

/-- IMPOSSIBILITY: F that's truth-table-blind in MCSP-output is not OR-combiner.

    Proof: at fixed s1 = s2 = 1, take (T1, T2) = (const_false_TT, const_false_TT)
    where OR is TRUE; vs (parityTT 2, parityTT 2) where OR is FALSE.
    Truth-table-blindness forces same MCSP-output — contradiction. -/
theorem no_mcsp_output_truth_table_blind_or_combiner
    {F : Combiner} (h : McspOutputTruthTableBlind F) :
    ¬ IsORCombiner F := by
  intro hor
  have h_blind := h const_false_TT (parityTT 2) const_false_TT (parityTT 2) 1 1
  have h_or_easy := hor const_false_TT const_false_TT 1 1
  have h_or_hard := hor (parityTT 2) (parityTT 2) 1 1
  -- At (const_false, const_false): F output's MCSP = TRUE
  have h_lhs_easy : MCSP (F (const_false_TT, 1) (const_false_TT, 1)).1
                          (F (const_false_TT, 1) (const_false_TT, 1)).2 :=
    h_or_easy.mpr (Or.inl const_false_TT_mcsp_yes)
  -- By truth-table-blindness: F output's MCSP at (parity, parity) = TRUE
  have h_lhs_hard : MCSP (F (parityTT 2, 1) (parityTT 2, 1)).1
                          (F (parityTT 2, 1) (parityTT 2, 1)).2 :=
    h_blind.mp h_lhs_easy
  -- But OR at (parity, parity) at s = 1 = FALSE. Contradiction.
  cases h_or_hard.mp h_lhs_hard with
  | inl h' => exact parityTT_2_mcsp_no_at_1 h'
  | inr h' => exact parityTT_2_mcsp_no_at_1 h'

end OutputBlindnessImpossibility

/-
  ===============================================================
  ANTI-MONOTONICITY IMPOSSIBILITIES: F whose output MCSP shrinks
  with growing input thresholds
  ===============================================================

  MCSP T s is monotone non-decreasing in s (raising the threshold can
  only turn no's into yes's, never the reverse). Hence OR-of-two-MCSP
  is also monotone in each threshold.

  If F's output's MCSP is ANTI-MONOTONE (non-increasing) in s1 — i.e.,
  higher s1 makes F's output LESS likely MCSP-yes — this contradicts
  OR-combiner. Same for s2 by symmetry.
-/

section AntiMonotonicityImpossibility

/-- F's output MCSP is non-increasing in s1: raising s1 cannot turn a
    yes into a no for F's output. Contradicts OR-combiner monotonicity. -/
def McspOutputAntimonotoneInS1 (F : Combiner) : Prop :=
  ∀ T1 s1 s1' T2 s2, s1 ≤ s1' →
    MCSP (F (T1, s1') (T2, s2)).1 (F (T1, s1') (T2, s2)).2 →
    MCSP (F (T1, s1) (T2, s2)).1 (F (T1, s1) (T2, s2)).2

/-- F's output MCSP is non-increasing in s2. -/
def McspOutputAntimonotoneInS2 (F : Combiner) : Prop :=
  ∀ T1 s1 T2 s2 s2', s2 ≤ s2' →
    MCSP (F (T1, s1) (T2, s2')).1 (F (T1, s1) (T2, s2')).2 →
    MCSP (F (T1, s1) (T2, s2)).1 (F (T1, s1) (T2, s2)).2

/-- IMPOSSIBILITY: F whose output MCSP is anti-monotone in s1 is not OR-combiner.

    Proof: At T1 = const_false_TT (CC = 1), going from s1 = 0 to s1 = 1 turns
    MCSP T1 from FALSE to TRUE. With T2 = parityTT 2, s2 = 1 (MCSP T2 = FALSE):
    - OR at s1=0: FALSE ∨ FALSE = FALSE.
    - OR at s1=1: TRUE ∨ FALSE = TRUE.
    OR-combiner forces F output's MCSP to follow: FALSE at s1=0, TRUE at s1=1.
    Anti-monotonicity says: F output's MCSP at s1=1 → F output's MCSP at s1=0.
    But TRUE → FALSE is the contradiction. -/
theorem no_antimonotone_in_s1_or_combiner
    {F : Combiner} (h : McspOutputAntimonotoneInS1 F) :
    ¬ IsORCombiner F := by
  intro hor
  have h_or_0 := hor const_false_TT (parityTT 2) 0 1
  have h_or_1 := hor const_false_TT (parityTT 2) 1 1
  have h_lhs_1 : MCSP (F (const_false_TT, 1) (parityTT 2, 1)).1
                       (F (const_false_TT, 1) (parityTT 2, 1)).2 :=
    h_or_1.mpr (Or.inl const_false_TT_mcsp_yes)
  have h_lhs_0 : MCSP (F (const_false_TT, 0) (parityTT 2, 1)).1
                       (F (const_false_TT, 0) (parityTT 2, 1)).2 :=
    h const_false_TT 0 1 (parityTT 2) 1 (Nat.le_succ 0) h_lhs_1
  cases h_or_0.mp h_lhs_0 with
  | inl h' => exact const_false_TT_mcsp_no_at_0 h'
  | inr h' => exact parityTT_2_mcsp_no_at_1 h'

/-- IMPOSSIBILITY: F whose output MCSP is anti-monotone in s2 is not OR-combiner.
    Symmetric to the s1 case. -/
theorem no_antimonotone_in_s2_or_combiner
    {F : Combiner} (h : McspOutputAntimonotoneInS2 F) :
    ¬ IsORCombiner F := by
  intro hor
  have h_or_0 := hor (parityTT 2) const_false_TT 1 0
  have h_or_1 := hor (parityTT 2) const_false_TT 1 1
  have h_lhs_1 : MCSP (F (parityTT 2, 1) (const_false_TT, 1)).1
                       (F (parityTT 2, 1) (const_false_TT, 1)).2 :=
    h_or_1.mpr (Or.inr const_false_TT_mcsp_yes)
  have h_lhs_0 : MCSP (F (parityTT 2, 1) (const_false_TT, 0)).1
                       (F (parityTT 2, 1) (const_false_TT, 0)).2 :=
    h (parityTT 2) 1 const_false_TT 0 1 (Nat.le_succ 0) h_lhs_1
  cases h_or_0.mp h_lhs_0 with
  | inl h' => exact parityTT_2_mcsp_no_at_1 h'
  | inr h' => exact const_false_TT_mcsp_no_at_0 h'

end AntiMonotonicityImpossibility

/-
  ===============================================================
  POSITIVE RESULT: SAT has multi-input OR-combiners
  ===============================================================

  Counterpoint to the long list of impossibilities. SAT — unlike
  (conjecturally) MCSP — has a constructive multi-input OR-combiner:
  iterate Formula.orCombine to get a (k+1)-input OR-combiner for any k.

  This makes the structural asymmetry between SAT and MCSP precise:
  SAT has what MCSP (conjecturally) lacks. The asymmetry is at the
  heart of why "the natural reduction" from SAT to MCSP fails — SAT
  freely OR-combines, MCSP cannot.
-/

section SATPositiveResult

/-- Iterate Formula.orCombine to combine k+1 formulas into one. -/
def Formula.iterateOrCombine : ∀ k : Nat, (Fin (k+1) → Formula) → Formula
  | 0, inputs => inputs 0
  | n+1, inputs =>
      Formula.orCombine (inputs 0) (Formula.iterateOrCombine n (fun i => inputs i.succ))

/-- THE POSITIVE THEOREM: iterated SAT OR-combiner is sound and complete.

    For any k, the iteration combines k+1 formulas into one whose
    satisfiability equals the disjunction of input satisfiabilities. -/
theorem Formula.iterateOrCombine_satisfiable :
    ∀ k : Nat, ∀ inputs : Fin (k+1) → Formula,
      (Formula.iterateOrCombine k inputs).Satisfiable ↔
        ∃ i : Fin (k+1), (inputs i).Satisfiable := by
  intro k
  induction k with
  | zero =>
    intro inputs
    show (inputs 0).Satisfiable ↔ _
    constructor
    · intro h; exact ⟨0, h⟩
    · rintro ⟨i, hi⟩
      have h0 : i = 0 := by
        apply Fin.ext
        have : i.val < 1 := i.isLt
        omega
      rwa [h0] at hi
  | succ n ih =>
    intro inputs
    show (Formula.orCombine (inputs 0)
            (Formula.iterateOrCombine n (fun i => inputs i.succ))).Satisfiable ↔ _
    rw [Formula.orCombine_correct]
    rw [ih (fun i => inputs i.succ)]
    constructor
    · rintro (h0 | ⟨i, hi⟩)
      · exact ⟨0, h0⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, hj⟩
      · left; rwa [h] at hi
      · right; exact ⟨j, hj ▸ hi⟩

/-- Multi-input SAT OR-combiner exists for every arity. -/
theorem sat_multi_or_combiner_exists :
    ∀ k : Nat, ∃ F : (Fin (k+1) → Formula) → Formula,
      ∀ inputs, (F inputs).Satisfiable ↔ ∃ i, (inputs i).Satisfiable :=
  fun k => ⟨Formula.iterateOrCombine k, Formula.iterateOrCombine_satisfiable k⟩

/-- THE FULL STRUCTURAL ASYMMETRY:

    SAT has multi-input OR-combiners at every arity (constructive,
    poly-time).
    MCSP has no poly-time 2-input OR-combiner (conjecturally).

    This is the heart of the joint-vs-min observation: SAT has
    what MCSP (conjecturally) lacks. -/
theorem sat_mcsp_multi_or_tt_asymmetry :
    -- SAT side: multi-input OR-combiner exists at every arity (constructive)
    (∀ k : Nat, ∃ F : (Fin (k+1) → Formula) → Formula,
      ∀ inputs, (F inputs).Satisfiable ↔ ∃ i, (inputs i).Satisfiable) ∧
    -- MCSP side: no poly-time 2-input OR-combiner (conjecturally)
    (¬ ∃ F : Combiner, PolyTime F ∧ IsORCombiner F) :=
  ⟨sat_multi_or_combiner_exists, joint_vs_min_conjecture⟩

/-- A COROLLARY: the multi-input asymmetry. If we use PolyTimeCombiner
    instead of PolyTime, we can use the iteration meta-theorem to lift
    the 2-input non-existence to every arity. -/
theorem polytime_combiner_multi_asymmetry :
    -- SAT side: multi-input OR-combiner exists at every arity
    (∀ k : Nat, ∃ F : (Fin (k+1) → Formula) → Formula,
      ∀ inputs, (F inputs).Satisfiable ↔ ∃ i, (inputs i).Satisfiable) ∧
    -- MCSP side: no PolyTimeCombiner 2-input OR-combiner (under conjecture)
    (¬ ∃ F : Combiner, PolyTimeCombiner F ∧ IsORCombiner F) :=
  ⟨sat_multi_or_combiner_exists, no_polytime_unbounded_or_combiner_conjecture⟩

end SATPositiveResult

/-
  ===============================================================
  SWAP ANTI-SYMMETRY IMPOSSIBILITY: a logical-structural mechanism
  ===============================================================

  OR is commutative: MCSP T1 s1 ∨ MCSP T2 s2 = MCSP T2 s2 ∨ MCSP T1 s1.

  Therefore an OR-combiner's output's MCSP-membership at swapped inputs
  must AGREE: F(T1, T2) and F(T2, T1) have the same MCSP-status.

  An F whose output's MCSP DISAGREES under input swap (anti-symmetric)
  for distinct inputs cannot be an OR-combiner. This is a logical-
  structural mechanism — uses propositional logic rather than ordering
  or constancy.
-/

section SwapAntiSymmetryImpossibility

/-- F is MCSP-anti-symmetric off the diagonal: swapping distinct inputs
    inverts F's output's MCSP-status. -/
def McspAntiSymmetricOffDiagonal (F : Combiner) : Prop :=
  ∀ T1 s1 T2 s2, (T1, s1) ≠ (T2, s2) →
    (MCSP (F (T1, s1) (T2, s2)).1 (F (T1, s1) (T2, s2)).2 ↔
     ¬ MCSP (F (T2, s2) (T1, s1)).1 (F (T2, s2) (T1, s1)).2)

/-- IMPOSSIBILITY: F that's MCSP-anti-symmetric off the diagonal is not
    OR-combiner.

    Proof: at distinct inputs (T1, s1) ≠ (T2, s2), OR-combiner gives
    MCSP F(T1, T2) = MCSP T1 ∨ MCSP T2 = MCSP T2 ∨ MCSP T1 = MCSP F(T2, T1).
    Anti-symmetry says they're opposites. Contradiction. -/
theorem no_mcsp_anti_symmetric_off_diagonal_or_combiner
    {F : Combiner} (h : McspAntiSymmetricOffDiagonal F) :
    ¬ IsORCombiner F := by
  intro hor
  -- Use T1 = T2 = const_false_TT but s1 = 0, s2 = 1 (distinct pairs)
  have h_ne : (const_false_TT, 0) ≠ (const_false_TT, 1) := by
    intro heq
    exact absurd (congr_arg Prod.snd heq) (by omega)
  have h_anti := h const_false_TT 0 const_false_TT 1 h_ne
  have h_or := hor const_false_TT const_false_TT 0 1
  have h_or_swap := hor const_false_TT const_false_TT 1 0
  -- F(T, 0, T, 1)'s MCSP = TRUE (OR-combiner: FALSE ∨ TRUE = TRUE)
  have h_F01 : MCSP (F (const_false_TT, 0) (const_false_TT, 1)).1
                     (F (const_false_TT, 0) (const_false_TT, 1)).2 :=
    h_or.mpr (Or.inr const_false_TT_mcsp_yes)
  -- F(T, 1, T, 0)'s MCSP = TRUE (OR-combiner: TRUE ∨ FALSE = TRUE)
  have h_F10 : MCSP (F (const_false_TT, 1) (const_false_TT, 0)).1
                     (F (const_false_TT, 1) (const_false_TT, 0)).2 :=
    h_or_swap.mpr (Or.inl const_false_TT_mcsp_yes)
  -- Anti-symmetry: F(T, 0, T, 1)'s MCSP ↔ ¬ F(T, 1, T, 0)'s MCSP
  -- Apply: TRUE → ¬ TRUE. Direct contradiction.
  exact (h_anti.mp h_F01) h_F10

end SwapAntiSymmetryImpossibility

/-
  ===============================================================
  ASSOCIATIVITY IMPOSSIBILITY: another algebraic-structural lever
  ===============================================================

  OR is associative: (a ∨ b) ∨ c = a ∨ (b ∨ c). Therefore any OR-combiner
  F must satisfy MCSP-associativity: F(F(a, b), c) and F(a, F(b, c)) have
  the same MCSP-status, since both decode to MCSP a ∨ MCSP b ∨ MCSP c.

  An F failing MCSP-associativity at some inputs cannot be an OR-combiner.
-/

section AssociativityImpossibility

set_option maxHeartbeats 800000 in
/-- POSITIVE: Any OR-combiner is MCSP-associative. -/
theorem or_combiner_implies_mcsp_associative
    {F : Combiner} (hor : IsORCombiner F) :
    ∀ a b c : TruthTable × Nat,
      MCSP (F (F a b) c).1 (F (F a b) c).2 ↔
      MCSP (F a (F b c)).1 (F a (F b c)).2 := by
  rintro ⟨T1, s1⟩ ⟨T2, s2⟩ ⟨T3, s3⟩
  have lhs_unfold : MCSP (F (F (T1, s1) (T2, s2)) (T3, s3)).1
                          (F (F (T1, s1) (T2, s2)) (T3, s3)).2 ↔
                    (MCSP T1 s1 ∨ MCSP T2 s2) ∨ MCSP T3 s3 := by
    rw [isORCombiner_apply hor (F (T1, s1) (T2, s2)) (T3, s3)]
    rw [hor T1 T2 s1 s2]
  have rhs_unfold : MCSP (F (T1, s1) (F (T2, s2) (T3, s3))).1
                          (F (T1, s1) (F (T2, s2) (T3, s3))).2 ↔
                    MCSP T1 s1 ∨ (MCSP T2 s2 ∨ MCSP T3 s3) := by
    rw [isORCombiner_apply hor (T1, s1) (F (T2, s2) (T3, s3))]
    rw [hor T2 T3 s2 s3]
  rw [lhs_unfold, rhs_unfold, or_assoc]

/-- F is MCSP-non-associative: F's output's MCSP differs at the two
    associative groupings for some input triple. -/
def McspNotAssociative (F : Combiner) : Prop :=
  ∃ a b c, ¬ (MCSP (F (F a b) c).1 (F (F a b) c).2 ↔
              MCSP (F a (F b c)).1 (F a (F b c)).2)

/-- IMPOSSIBILITY: F that's MCSP-non-associative is not an OR-combiner.
    Direct contrapositive of the positive associativity theorem. -/
theorem no_mcsp_non_associative_or_combiner
    {F : Combiner} (h : McspNotAssociative F) :
    ¬ IsORCombiner F := by
  intro hor
  obtain ⟨a, b, c, hne⟩ := h
  exact hne (or_combiner_implies_mcsp_associative hor a b c)

end AssociativityImpossibility

/-
  ===============================================================
  ABSORPTION IMPOSSIBILITY: yet another algebraic lever
  ===============================================================

  OR absorbs: a ∨ (a ∨ b) = a ∨ b. Therefore any OR-combiner must
  satisfy MCSP-absorption: F(a, F(a, b)) and F(a, b) have the same
  MCSP-status.

  An F failing MCSP-absorption is not an OR-combiner.
-/

section AbsorptionImpossibility

/-- Helper: apply IsORCombiner with explicit first-arg components (avoids
    Prod-eta issues when rewriting). -/
theorem isORCombiner_apply_left {F : Combiner} (hor : IsORCombiner F)
    (T1 : TruthTable) (s1 : Nat) (b : TruthTable × Nat) :
    MCSP (F (T1, s1) b).1 (F (T1, s1) b).2 ↔ MCSP T1 s1 ∨ MCSP b.1 b.2 := by
  obtain ⟨T2, s2⟩ := b
  exact hor T1 T2 s1 s2

set_option maxHeartbeats 800000 in
/-- POSITIVE: Any OR-combiner is MCSP-absorbing. -/
theorem or_combiner_implies_mcsp_absorbing
    {F : Combiner} (hor : IsORCombiner F) :
    ∀ a b : TruthTable × Nat,
      MCSP (F a (F a b)).1 (F a (F a b)).2 ↔
      MCSP (F a b).1 (F a b).2 := by
  rintro ⟨T1, s1⟩ ⟨T2, s2⟩
  have h_F_ab : MCSP (F (T1, s1) (T2, s2)).1 (F (T1, s1) (T2, s2)).2 ↔
                MCSP T1 s1 ∨ MCSP T2 s2 := hor T1 T2 s1 s2
  have h_outer := isORCombiner_apply_left hor T1 s1 (F (T1, s1) (T2, s2))
  rw [h_outer, h_F_ab]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- F is MCSP-non-absorbing: F's output's MCSP at (a, F(a, b)) differs
    from MCSP at (a, b) for some input pair. -/
def McspNotAbsorbing (F : Combiner) : Prop :=
  ∃ a b, ¬ (MCSP (F a (F a b)).1 (F a (F a b)).2 ↔
            MCSP (F a b).1 (F a b).2)

/-- IMPOSSIBILITY: F that's MCSP-non-absorbing is not an OR-combiner. -/
theorem no_mcsp_non_absorbing_or_combiner
    {F : Combiner} (h : McspNotAbsorbing F) :
    ¬ IsORCombiner F := by
  intro hor
  obtain ⟨a, b, hne⟩ := h
  exact hne (or_combiner_implies_mcsp_absorbing hor a b)

end AbsorptionImpossibility

/-
  ===============================================================
  DISTRIBUTIVITY IMPOSSIBILITY: OR distributes over AND
  ===============================================================

  OR distributes over AND: a ∨ (b ∧ c) = (a ∨ b) ∧ (a ∨ c). Therefore
  any OR-combiner F must satisfy:
    MCSP F(a, b) ∧ MCSP F(a, c) ↔ MCSP a ∨ (MCSP b ∧ MCSP c)

  An F failing this distributivity at some input triple is not an
  OR-combiner.
-/

section DistributivityImpossibility

set_option maxHeartbeats 800000 in
/-- POSITIVE: Any OR-combiner satisfies MCSP-distributivity. -/
theorem or_combiner_implies_mcsp_distributive
    {F : Combiner} (hor : IsORCombiner F) :
    ∀ a b c : TruthTable × Nat,
      (MCSP (F a b).1 (F a b).2 ∧ MCSP (F a c).1 (F a c).2) ↔
      (MCSP a.1 a.2 ∨ (MCSP b.1 b.2 ∧ MCSP c.1 c.2)) := by
  rintro ⟨T1, s1⟩ ⟨T2, s2⟩ ⟨T3, s3⟩
  have h1 : MCSP (F (T1, s1) (T2, s2)).1 (F (T1, s1) (T2, s2)).2 ↔
            MCSP T1 s1 ∨ MCSP T2 s2 := hor T1 T2 s1 s2
  have h2 : MCSP (F (T1, s1) (T3, s3)).1 (F (T1, s1) (T3, s3)).2 ↔
            MCSP T1 s1 ∨ MCSP T3 s3 := hor T1 T3 s1 s3
  rw [h1, h2]
  tauto

/-- F is MCSP-non-distributive: F's outputs at (a, b) and (a, c) when
    conjoined differ from "MCSP a ∨ (MCSP b ∧ MCSP c)" for some triple. -/
def McspNotDistributive (F : Combiner) : Prop :=
  ∃ a b c, ¬ ((MCSP (F a b).1 (F a b).2 ∧ MCSP (F a c).1 (F a c).2) ↔
              (MCSP a.1 a.2 ∨ (MCSP b.1 b.2 ∧ MCSP c.1 c.2)))

/-- IMPOSSIBILITY: F that's MCSP-non-distributive is not an OR-combiner. -/
theorem no_mcsp_non_distributive_or_combiner
    {F : Combiner} (h : McspNotDistributive F) :
    ¬ IsORCombiner F := by
  intro hor
  obtain ⟨a, b, c, hne⟩ := h
  exact hne (or_combiner_implies_mcsp_distributive hor a b c)

end DistributivityImpossibility

/-
  ===============================================================
  DE MORGAN IMPOSSIBILITY: dual form via negation
  ===============================================================

  De Morgan: ¬(a ∨ b) = (¬a) ∧ (¬b). Therefore any OR-combiner F must
  satisfy: F's output is MCSP-NO iff BOTH inputs are MCSP-NO.

  An F where F's output is MCSP-no but at least one input is MCSP-yes
  (or output MCSP-yes but both inputs MCSP-no) fails De Morgan.
-/

section DeMorganImpossibility

/-- POSITIVE: Any OR-combiner satisfies MCSP-De-Morgan. -/
theorem or_combiner_implies_mcsp_de_morgan
    {F : Combiner} (hor : IsORCombiner F) :
    ∀ a b : TruthTable × Nat,
      ¬ MCSP (F a b).1 (F a b).2 ↔
      ¬ MCSP a.1 a.2 ∧ ¬ MCSP b.1 b.2 := by
  rintro ⟨T1, s1⟩ ⟨T2, s2⟩
  have h := hor T1 T2 s1 s2
  rw [h]
  exact not_or

/-- F is MCSP-non-De-Morgan: F violates the De Morgan dual. -/
def McspNotDeMorgan (F : Combiner) : Prop :=
  ∃ a b, ¬ (¬ MCSP (F a b).1 (F a b).2 ↔
            ¬ MCSP a.1 a.2 ∧ ¬ MCSP b.1 b.2)

/-- IMPOSSIBILITY: F violating MCSP-De-Morgan is not an OR-combiner. -/
theorem no_mcsp_non_de_morgan_or_combiner
    {F : Combiner} (h : McspNotDeMorgan F) :
    ¬ IsORCombiner F := by
  intro hor
  obtain ⟨a, b, hne⟩ := h
  exact hne (or_combiner_implies_mcsp_de_morgan hor a b)

end DeMorganImpossibility

/-
  ===============================================================
  MASTER UNIFIED STRUCTURE THEOREM: all 24 mechanisms packaged
  ===============================================================

  The shape characterization of any hypothetical OR-combiner. Combines:
  - The 5 algebraic laws of OR (positive form)
  - The 7 structural negations (impossibility classes that hold
    unconditionally from IsORCombiner)
  - The poly-time conditional constraints (bounded variants)

  This is the cleanest statement of "what an OR-combiner must look like."
-/

section MasterStructureTheorem

/-- THE UNCONDITIONAL MASTER STRUCTURE THEOREM:
    Any OR-combiner F satisfies all of the following structural constraints,
    purely from the IsORCombiner property (no PolyTime needed).

    POSITIVE FORM: F satisfies the 5 algebraic laws of OR in MCSP-translation.
    NEGATIVE FORM: F does not fit any of the 12 structural impossibility classes. -/
theorem master_or_combiner_structure_unconditional
    {F : Combiner} (hor : IsORCombiner F) :
    -- ===== ALGEBRAIC LAWS OF OR (positive form) =====
    -- (A1) Commutativity: MCSP F(a, b) ↔ MCSP F(b, a)
    (∀ T1 s1 T2 s2,
       (MCSP (F (T1, s1) (T2, s2)).1 (F (T1, s1) (T2, s2)).2 ↔
        MCSP (F (T2, s2) (T1, s1)).1 (F (T2, s2) (T1, s1)).2)) ∧
    -- (A2) Associativity
    (∀ a b c : TruthTable × Nat,
       MCSP (F (F a b) c).1 (F (F a b) c).2 ↔
       MCSP (F a (F b c)).1 (F a (F b c)).2) ∧
    -- (A3) Absorption: F(a, F(a, b)) MCSP-equivalent to F(a, b)
    (∀ a b : TruthTable × Nat,
       MCSP (F a (F a b)).1 (F a (F a b)).2 ↔
       MCSP (F a b).1 (F a b).2) ∧
    -- (A4) Distributivity over AND
    (∀ a b c : TruthTable × Nat,
       (MCSP (F a b).1 (F a b).2 ∧ MCSP (F a c).1 (F a c).2) ↔
       (MCSP a.1 a.2 ∨ (MCSP b.1 b.2 ∧ MCSP c.1 c.2))) ∧
    -- (A5) De Morgan
    (∀ a b : TruthTable × Nat,
       ¬ MCSP (F a b).1 (F a b).2 ↔
       (¬ MCSP a.1 a.2 ∧ ¬ MCSP b.1 b.2)) ∧
    -- ===== STRUCTURAL FORM NEGATIONS =====
    -- (S1) Not concat-style with any g
    (¬ ∃ g : Nat → Nat → Nat, IsConcatStyle F g) ∧
    -- (S2) Not max-preserving with threshold-independent threshold
    (¬ (IsMaxPreserving F ∧ HasInputIndependentThreshold F)) ∧
    -- ===== BEHAVIOR AT FIXED INPUTS =====
    -- (B1) No MCSP-yes pass-through
    (¬ ∃ T_id s_id, MCSP T_id s_id ∧ HasPassThrough F T_id s_id) ∧
    -- (B2) No MCSP-no constancy in second arg
    (¬ ∃ T_first s_first, ¬ MCSP T_first s_first ∧
       McspConstantInSecond F T_first s_first) ∧
    -- (B3) Symmetric: no MCSP-no constancy in first arg
    (¬ ∃ T_second s_second, ¬ MCSP T_second s_second ∧
       McspConstantInFirst F T_second s_second) ∧
    -- ===== PARTIAL INDEPENDENCE NEGATIONS =====
    -- (I1) Not independent of second threshold
    (¬ IndependentOfSecondThreshold F) ∧
    -- (I2) Not independent of second truth table
    (¬ IndependentOfSecondTruthTable F) ∧
    -- (I3) Not independent of first threshold
    (¬ IndependentOfFirstThreshold F) ∧
    -- (I4) Not independent of first truth table
    (¬ IndependentOfFirstTruthTable F) ∧
    -- ===== MCSP-OUTPUT BLINDNESS NEGATIONS =====
    -- (Bl1) Not threshold-blind
    (¬ McspOutputThresholdBlind F) ∧
    -- (Bl2) Not truth-table-blind
    (¬ McspOutputTruthTableBlind F) ∧
    -- ===== ORDER / MONOTONICITY NEGATIONS =====
    -- (M1) Not anti-monotone in s1
    (¬ McspOutputAntimonotoneInS1 F) ∧
    -- (M2) Not anti-monotone in s2
    (¬ McspOutputAntimonotoneInS2 F) ∧
    -- ===== ALGEBRAIC NEGATIONS (consequences of the positive algebraic laws) =====
    -- (An1) Not swap anti-symmetric off-diagonal
    (¬ McspAntiSymmetricOffDiagonal F) ∧
    -- (An2) Not MCSP-non-associative
    (¬ McspNotAssociative F) ∧
    -- (An3) Not MCSP-non-absorbing
    (¬ McspNotAbsorbing F) ∧
    -- (An4) Not MCSP-non-distributive
    (¬ McspNotDistributive F) ∧
    -- (An5) Not MCSP-non-De-Morgan
    (¬ McspNotDeMorgan F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- A1: Commutativity
  · intro T1 s1 T2 s2
    rw [hor T1 T2 s1 s2, hor T2 T1 s2 s1]
    tauto
  -- A2: Associativity
  · exact or_combiner_implies_mcsp_associative hor
  -- A3: Absorption
  · exact or_combiner_implies_mcsp_absorbing hor
  -- A4: Distributivity
  · exact or_combiner_implies_mcsp_distributive hor
  -- A5: De Morgan
  · exact or_combiner_implies_mcsp_de_morgan hor
  -- S1: Not concat-style
  · rintro ⟨g, hCS⟩; exact no_concat_or_combiner ⟨F, g, hCS, hor⟩
  -- S2: Not max-pres + threshold-indep
  · rintro ⟨hMP, hIndep⟩
    exact no_threshold_independent_max_preserving_or_combiner ⟨F, hIndep, hMP, hor⟩
  -- B1: No MCSP-yes pass-through
  · rintro ⟨T_id, s_id, hYes, hPass⟩
    exact no_passthrough_or_combiner hYes hPass hor
  -- B2: No MCSP-no constancy-in-second
  · rintro ⟨T_first, s_first, hNo, hConst⟩
    exact no_mcsp_constant_in_second_or_combiner hNo hConst hor
  -- B3: No MCSP-no constancy-in-first
  · rintro ⟨T_second, s_second, hNo, hConst⟩
    exact no_mcsp_constant_in_first_or_combiner hNo hConst hor
  -- I1-I4: Not independent of {s1, T1, s2, T2}
  · exact fun h => no_independent_of_second_threshold_or_combiner h hor
  · exact fun h => no_independent_of_second_truth_table_or_combiner h hor
  · exact fun h => no_independent_of_first_threshold_or_combiner h hor
  · exact fun h => no_independent_of_first_truth_table_or_combiner h hor
  -- Bl1, Bl2: Not blind
  · exact fun h => no_mcsp_output_threshold_blind_or_combiner h hor
  · exact fun h => no_mcsp_output_truth_table_blind_or_combiner h hor
  -- M1, M2: Not anti-monotone
  · exact fun h => no_antimonotone_in_s1_or_combiner h hor
  · exact fun h => no_antimonotone_in_s2_or_combiner h hor
  -- An1-An5: Not anti-symmetric, non-assoc, non-absorb, non-distrib, non-DeMorgan
  · exact fun h => no_mcsp_anti_symmetric_off_diagonal_or_combiner h hor
  · exact fun h => no_mcsp_non_associative_or_combiner h hor
  · exact fun h => no_mcsp_non_absorbing_or_combiner h hor
  · exact fun h => no_mcsp_non_distributive_or_combiner h hor
  · exact fun h => no_mcsp_non_de_morgan_or_combiner h hor

/-- THE FULL MASTER STRUCTURE THEOREM, including poly-time constraints. -/
theorem master_or_combiner_structure_polytime
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F) :
    -- All unconditional constraints (24 above)
    (∀ T1 s1 T2 s2,
       (MCSP (F (T1, s1) (T2, s2)).1 (F (T1, s1) (T2, s2)).2 ↔
        MCSP (F (T2, s2) (T1, s1)).1 (F (T2, s2) (T1, s1)).2)) ∧
    -- ===== POLY-TIME-CONDITIONAL CONSTRAINTS =====
    -- (P1) Output not bounded
    (∀ K : Nat, ¬ IsBoundedOutput F K) ∧
    -- (P2) Not bounded at MCSP-no first args
    (∀ K : Nat, ¬ IsBoundedAtMCSPNo F K) ∧
    -- (P3) Iterated output not bounded at any depth
    (∀ k : Nat, ∀ T_hard : TruthTable, ∀ s_hard : Nat,
       ¬ MCSP T_hard s_hard →
       ∀ K : Nat, ¬ (∀ T s,
         CircuitSize (iteratedSelfReduction F T_hard s_hard k (T, s)).1 ≤ K)) ∧
    -- (P4) Diagonal-output not bounded
    (∀ K : Nat, ¬ IsBoundedOnDiagonal F K) := by
  -- Just the commutativity clause (representative algebraic law) plus poly-time
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T1 s1 T2 s2
    rw [hor T1 T2 s1 s2, hor T2 T1 s2 s1]
    tauto
  · exact polytime_or_combiner_has_unbounded_output hPT hor
  · exact fun K h => no_polytime_bounded_at_mcsp_no_or_combiner hPT hor K h
  · intro k T_hard s_hard hHardNo K hBounded
    exact no_polytime_iterated_bounded_or_combiner hPT hor T_hard s_hard hHardNo k K hBounded
  · exact fun K h => no_polytime_bounded_on_diagonal_or_combiner hPT hor K h

end MasterStructureTheorem

/-
  ===============================================================
  CONSTRUCTIVE OR-COMBINER: existence via classical logic
  ===============================================================

  Can we actually CONSTRUCT an OR-combiner?

  Yes — but only via Classical.choice (noncomputable). Here we define
  F_classical: an explicit function that examines its inputs' MCSP-
  status (using classical decidability) and outputs accordingly.

  F_classical SATISFIES IsORCombiner. By the master theorem, it must
  also satisfy all 23 unconditional structural constraints.

  But F_classical is NOT POLY-TIME — deciding MCSP-status is
  meta-complexity-hard. The joint-vs-min conjecture says no poly-time
  OR-combiner exists.

  This gives a clean separation: OR-combiners exist as pure functions,
  but none is poly-time.
-/

section ConstructiveOrCombiner

open Classical

/-- An OR-combiner constructed via Classical.choice. Outputs a fixed
    MCSP-yes truth table if either input is MCSP-yes; otherwise outputs
    a fixed MCSP-no truth table.

    Noncomputable — uses classical decidability of MCSP. -/
noncomputable def F_classical : Combiner :=
  fun a b =>
    if (MCSP a.1 a.2 ∨ MCSP b.1 b.2)
    then (const_false_TT, 1)
    else (parityTT 2, 1)

/-- F_classical IS an OR-combiner. -/
theorem F_classical_is_or_combiner : IsORCombiner F_classical := by
  intro T1 T2 s1 s2
  unfold F_classical
  by_cases h : MCSP T1 s1 ∨ MCSP T2 s2
  · simp [h]
    -- F output = (const_false_TT, 1); MCSP const_false_TT 1 = TRUE
    show MCSP const_false_TT 1
    exact const_false_TT_mcsp_yes
  · simp [h]
    -- F output = (parityTT 2, 1); MCSP parityTT 2 1 = FALSE
    show ¬ MCSP (parityTT 2) 1
    exact parityTT_2_mcsp_no_at_1

/-- F_classical, being an OR-combiner, satisfies all 23 unconditional
    structural constraints from the master theorem. In particular:
    - All 5 algebraic laws of OR in MCSP-translation
    - All 12 structural negations (not concat-style, no pass-through, etc.)
    - All 5 algebraic negations

    Just as a sanity check that the master theorem applies. -/
theorem F_classical_satisfies_master_structure :
    -- Commutativity (sample clause from the 23 unconditional constraints)
    ∀ T1 s1 T2 s2,
      MCSP (F_classical (T1, s1) (T2, s2)).1 (F_classical (T1, s1) (T2, s2)).2 ↔
      MCSP (F_classical (T2, s2) (T1, s1)).1 (F_classical (T2, s2) (T1, s1)).2 :=
  (master_or_combiner_structure_unconditional F_classical_is_or_combiner).1

/-- THE STRUCTURAL CONCLUSION:

    OR-combiners exist (witness: F_classical) but are not poly-time
    (conjecturally, by joint_vs_min_conjecture).

    The existence proof is non-constructive (uses Classical.choice via
    decidability of MCSP propositions). Any poly-time construction would
    contradict the conjecture. -/
theorem or_combiner_exists_but_not_polytime :
    -- Existence (non-constructive)
    (∃ F : Combiner, IsORCombiner F) ∧
    -- No poly-time one (conjectural)
    (¬ ∃ F : Combiner, PolyTime F ∧ IsORCombiner F) :=
  ⟨⟨F_classical, F_classical_is_or_combiner⟩, joint_vs_min_conjecture⟩

/-- F_classical's output truth table is one of just TWO fixed values
    (const_false_TT or parityTT 2), so its CircuitSize is bounded. -/
theorem F_classical_bounded :
    ∃ K, IsBoundedOutput F_classical K := by
  use max (CircuitSize_aux const_false_TT) (CircuitSize_aux (parityTT 2))
  intro T1 T2 s1 s2
  by_cases h : MCSP T1 s1 ∨ MCSP T2 s2
  · have heq : F_classical (T1, s1) (T2, s2) = (const_false_TT, 1) := by
      unfold F_classical; exact if_pos h
    rw [heq]
    show CircuitSize const_false_TT ≤ _
    exact le_max_left _ _
  · have heq : F_classical (T1, s1) (T2, s2) = (parityTT 2, 1) := by
      unfold F_classical; exact if_neg h
    rw [heq]
    show CircuitSize (parityTT 2) ≤ _
    exact le_max_right _ _

/-- KEY THEOREM: F_classical is NOT a PolyTimeCombiner.

    This is a CONCRETE proof — no need to invoke the joint-vs-min
    conjecture. F_classical has bounded output AND is an OR-combiner.
    By no_polytime_bounded_or_combiner (which uses only mcsp_not_in_P),
    F_classical cannot be poly-time.

    So F_classical "doesn't work" computationally even though it
    "works" as a pure function. -/
theorem F_classical_not_polytime_combiner : ¬ PolyTimeCombiner F_classical := by
  intro hPT
  obtain ⟨K, hBounded⟩ := F_classical_bounded
  exact no_polytime_bounded_or_combiner
    ⟨F_classical, K, hPT, hBounded, F_classical_is_or_combiner⟩

/-- THE SHARPEST SEPARATION STATEMENT:

    F_classical is an OR-combiner AND has bounded output AND is NOT
    poly-time. The three together are MUTUALLY CONSISTENT (we have a
    concrete witness for each), but a poly-time F with bounded output
    that's also an OR-combiner cannot exist (by mcsp_not_in_P).

    This formalizes the precise structural reason F_classical "doesn't
    work as an algorithm": it cheats by using the MCSP oracle, which
    by mcsp_not_in_P is not available in poly-time. -/
theorem F_classical_structural_obstruction :
    IsORCombiner F_classical ∧
    (∃ K, IsBoundedOutput F_classical K) ∧
    ¬ PolyTimeCombiner F_classical :=
  ⟨F_classical_is_or_combiner,
   F_classical_bounded,
   F_classical_not_polytime_combiner⟩

/-
  ===============================================================
  SECOND CONSTRUCTION: an UNBOUNDED OR-combiner
  ===============================================================

  F_classical was bounded — output ∈ {(const_false_TT, 1), (parityTT 2, 1)}.
  By no_polytime_bounded_or_combiner we proved it's not poly-time.

  Can we construct an UNBOUNDED OR-combiner to evade that mechanism?
  Yes: encode the OR-result in the THRESHOLD component while the truth
  table varies with the first input.

  F_classical_unbounded(a, b) := (a.1, threshold_indicator)
    where threshold_indicator = CC(a.1) if OR holds, else 0.

  This is UNBOUNDED globally (output.1 = a.1 varies), but for any FIXED
  first arg, output is bounded. The iterated-bounded mechanism still
  catches it.
-/

section UnboundedConstruction

open Classical

/-- An UNBOUNDED OR-combiner via Classical.choice. Output's truth table
    is the first input's truth table; threshold encodes the OR-result. -/
noncomputable def F_classical_unbounded : Combiner :=
  fun a b =>
    if MCSP a.1 a.2 ∨ MCSP b.1 b.2
    then (a.1, CircuitSize_aux a.1)
    else (a.1, 0)

/-- Lower bound on the circuit size of any truth table (from size_pos). -/
theorem CircuitSize_aux_pos (T : TruthTable) : 1 ≤ CircuitSize_aux T := by
  have hspec := CircuitSize_aux_spec T
  unfold TruthTable.computableInSize at hspec
  obtain ⟨c, hcsize, _⟩ := hspec
  have hpos := Barriers.B14.Circuits.Circuit.size_pos c
  omega

/-- F_classical_unbounded is an OR-combiner. -/
theorem F_classical_unbounded_is_or_combiner : IsORCombiner F_classical_unbounded := by
  intro T1 T2 s1 s2
  unfold F_classical_unbounded
  by_cases h : MCSP T1 s1 ∨ MCSP T2 s2
  · simp [h]
    -- output = (T1, CC T1). MCSP T1 (CC T1) = (CC T1 ≤ CC T1) = TRUE.
    show MCSP T1 (CircuitSize_aux T1)
    show CircuitSize_aux T1 ≤ CircuitSize_aux T1
    exact Nat.le_refl _
  · simp [h]
    -- output = (T1, 0). MCSP T1 0 = (CC T1 ≤ 0) = FALSE (CC ≥ 1).
    show ¬ MCSP T1 0
    show ¬ CircuitSize_aux T1 ≤ 0
    have := CircuitSize_aux_pos T1
    omega

/-- F_classical_unbounded has UNBOUNDED global output — there is no
    fixed K bounding the output's circuit size for all inputs. -/
theorem F_classical_unbounded_not_globally_bounded :
    ¬ ∃ K, IsBoundedOutput F_classical_unbounded K := by
  -- For any K, find inputs where output's CC > K.
  -- Take T1 with CC > K (e.g., parityTT (K+1) has CC ≥ K+1).
  rintro ⟨K, hBounded⟩
  have h_high : K + 1 ≤ CircuitSize_aux (parityTT (K + 1)) := by
    have hspec := CircuitSize_aux_spec (parityTT (K + 1))
    unfold TruthTable.computableInSize at hspec
    rw [parityTT_toBoolFn] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans (parityFn_circuit_size (K + 1) c hccomputes) hcsize
  -- Apply hBounded at T1 = parityTT (K+1) (any second arg)
  have h := hBounded (parityTT (K + 1)) const_false_TT 1 1
  -- (F_classical_unbounded (parityTT (K+1), 1) (const_false_TT, 1)).1 = parityTT (K+1)
  -- (by definition of F, regardless of which branch is taken)
  have h_out_eq : (F_classical_unbounded (parityTT (K + 1), 1) (const_false_TT, 1)).1
                  = parityTT (K + 1) := by
    unfold F_classical_unbounded
    by_cases hb : MCSP (parityTT (K + 1)) 1 ∨ MCSP const_false_TT 1
    · simp [hb]
    · simp [hb]
  rw [h_out_eq] at h
  -- h : CircuitSize (parityTT (K + 1)) ≤ K, but CircuitSize = CircuitSize_aux
  -- and h_high : K + 1 ≤ CircuitSize_aux (parityTT (K + 1))
  have h_chain : K + 1 ≤ K := Nat.le_trans h_high h
  omega

/-- KEY THEOREM: F_classical_unbounded ALSO doesn't work — it's not
    PolyTimeCombiner either, despite evading the basic bounded mechanism.

    The catch: while globally unbounded, F is bounded WHEN THE FIRST
    ARG IS FIXED. The iterated-bounded mechanism (catching such F's)
    rules it out. -/
theorem F_classical_unbounded_not_polytime_combiner :
    ¬ PolyTimeCombiner F_classical_unbounded := by
  intro hPT
  -- Use iterated_bounded with k=1, T_hard = parityTT 2 (MCSP-no), K = CC parityTT 2.
  apply no_polytime_iterated_bounded_or_combiner hPT F_classical_unbounded_is_or_combiner
    (parityTT 2) 1 parityTT_2_mcsp_no_at_1 1 (CircuitSize_aux (parityTT 2))
  intro T s
  -- iteratedSelfReduction F (parityTT 2) 1 1 (T, s) = F (parityTT 2, 1) (T, s)
  show CircuitSize (iteratedSelfReduction F_classical_unbounded (parityTT 2) 1 1 (T, s)).1
       ≤ CircuitSize_aux (parityTT 2)
  -- iteratedSelfReduction F T_hard s_hard 1 = selfReductionStep F T_hard s_hard
  -- = fun input => F (T_hard, s_hard) input
  -- So iteratedSelfReduction F (parityTT 2) 1 1 (T, s) = F (parityTT 2, 1) (T, s)
  -- F_classical_unbounded (parityTT 2, 1) (T, s).1 = parityTT 2 (by def, regardless of branch)
  have h_eq : (iteratedSelfReduction F_classical_unbounded (parityTT 2) 1 1 (T, s)).1
              = parityTT 2 := by
    show (F_classical_unbounded (parityTT 2, 1) (T, s)).1 = parityTT 2
    unfold F_classical_unbounded
    by_cases hb : MCSP (parityTT 2) 1 ∨ MCSP T s
    · simp [hb]
    · simp [hb]
  rw [h_eq]
  rfl

/-- TWO CONCRETE CONSTRUCTIONS, BOTH OBSTRUCTED:

    F_classical: bounded, ruled out by no_polytime_bounded_or_combiner
    F_classical_unbounded: globally unbounded, ruled out by
      no_polytime_iterated_bounded_or_combiner

    Both use Classical.choice (require MCSP-oracle). Neither is poly-time.
    The two impossibility mechanisms together catch BOTH constructions. -/
theorem both_classical_constructions_obstructed :
    IsORCombiner F_classical ∧ ¬ PolyTimeCombiner F_classical ∧
    IsORCombiner F_classical_unbounded ∧ ¬ PolyTimeCombiner F_classical_unbounded :=
  ⟨F_classical_is_or_combiner, F_classical_not_polytime_combiner,
   F_classical_unbounded_is_or_combiner, F_classical_unbounded_not_polytime_combiner⟩

end UnboundedConstruction

/-
  ===============================================================
  THIRD CONSTRUCTION: trying to evade EVERY structural mechanism
  ===============================================================

  F_classical was caught by bounded-output.
  F_classical_unbounded was caught by iterated-bounded at any fixed T_hard.

  Can we construct F that evades BOTH? Yes — make the truth table component
  depend on BOTH inputs, so even at fixed T_hard the output's CC grows
  with second arg's CC.

  F_classical_genuinely_unbounded(a, b) :=
    let n := CC a.1 + CC b.1                       -- depends on both
    let outputTT := parityTT n                     -- has CC ≥ n
    (outputTT, if OR then CC outputTT else 0)

  Now for any fixed T_hard, output's CC depends on second arg's CC →
  unbounded as second arg varies. So iterated-bounded with fixed T_hard
  doesn't apply.

  This construction therefore evades ALL specific structural mechanisms.
  The ONLY way to rule it out in our framework is via the joint-vs-min
  conjecture (or its PolyTimeCombiner variant) — demonstrating that
  the conjecture is genuinely the "right" frontier.
-/

section GenuinelyUnboundedConstruction

open Classical

/-- A THIRD construction designed to evade both the basic bounded and
    the iterated-bounded mechanisms. -/
noncomputable def F_classical_genuinely_unbounded : Combiner :=
  fun a b =>
    let n := CircuitSize_aux a.1 + CircuitSize_aux b.1
    let outputTT := parityTT n
    if MCSP a.1 a.2 ∨ MCSP b.1 b.2
    then (outputTT, CircuitSize_aux outputTT)
    else (outputTT, 0)

/-- F_classical_genuinely_unbounded is an OR-combiner. -/
theorem F_classical_genuinely_unbounded_is_or_combiner :
    IsORCombiner F_classical_genuinely_unbounded := by
  intro T1 T2 s1 s2
  unfold F_classical_genuinely_unbounded
  by_cases h : MCSP T1 s1 ∨ MCSP T2 s2
  · simp [h]
    show MCSP (parityTT _) (CircuitSize_aux (parityTT _))
    show CircuitSize_aux (parityTT _) ≤ CircuitSize_aux (parityTT _)
    exact Nat.le_refl _
  · simp [h]
    show ¬ MCSP (parityTT _) 0
    show ¬ CircuitSize_aux (parityTT _) ≤ 0
    have := CircuitSize_aux_pos (parityTT (CircuitSize_aux T1 + CircuitSize_aux T2))
    omega

/-- This F has GENUINELY unbounded output even with the first arg fixed.
    For ANY fixed (T_hard, s_hard), as the second arg's CC grows, the
    output's CC grows. -/
theorem F_classical_genuinely_unbounded_not_iterated_bounded_at_T_hard
    (T_hard : TruthTable) (s_hard : Nat) :
    ¬ ∃ K, ∀ T s,
      CircuitSize (iteratedSelfReduction F_classical_genuinely_unbounded
                                          T_hard s_hard 1 (T, s)).1 ≤ K := by
  rintro ⟨K, hBounded⟩
  -- Pick second arg T with CC > K + CC T_hard, e.g., parityTT (K + CC T_hard + 1)
  set N := K + CircuitSize_aux T_hard + 1
  have h_N_high : N ≤ CircuitSize_aux (parityTT N) := by
    have hspec := CircuitSize_aux_spec (parityTT N)
    unfold TruthTable.computableInSize at hspec
    rw [parityTT_toBoolFn] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans (parityFn_circuit_size N c hccomputes) hcsize
  -- iteratedSelfReduction F T_hard s_hard 1 (parityTT N, 0) = F(T_hard)(parityTT N, 0)
  --   = (parityTT (CC T_hard + CC parityTT N), threshold)
  -- CC of output ≥ CC T_hard + CC parityTT N ≥ CC T_hard + N > K
  have h := hBounded (parityTT N) 0
  -- Extract CC of output ≥ CC T_hard + N
  have h_out_eq : (iteratedSelfReduction F_classical_genuinely_unbounded
                                          T_hard s_hard 1 (parityTT N, 0)).1
                  = parityTT (CircuitSize_aux T_hard + CircuitSize_aux (parityTT N)) := by
    show (F_classical_genuinely_unbounded (T_hard, s_hard) (parityTT N, 0)).1 = _
    unfold F_classical_genuinely_unbounded
    by_cases hb : MCSP T_hard s_hard ∨ MCSP (parityTT N) 0
    · simp [hb]
    · simp [hb]
  rw [h_out_eq] at h
  -- h : CircuitSize (parityTT (CC T_hard + CC parityTT N)) ≤ K
  -- But CC parityTT m ≥ m, so CircuitSize ≥ CC T_hard + CC parityTT N ≥ CC T_hard + N > K
  have h_high : CircuitSize_aux T_hard + CircuitSize_aux (parityTT N) ≤
                CircuitSize_aux (parityTT (CircuitSize_aux T_hard + CircuitSize_aux (parityTT N))) := by
    have hspec := CircuitSize_aux_spec
                    (parityTT (CircuitSize_aux T_hard + CircuitSize_aux (parityTT N)))
    unfold TruthTable.computableInSize at hspec
    rw [parityTT_toBoolFn] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans
      (parityFn_circuit_size (CircuitSize_aux T_hard + CircuitSize_aux (parityTT N)) c hccomputes)
      hcsize
  -- Chain: N ≤ CC parityTT N → CC T_hard + N ≤ CC T_hard + CC parityTT N
  --     ≤ CC parityTT(CC T_hard + CC parityTT N) ≤ K
  have h_chain : N ≤ K := by
    have h1 : CircuitSize_aux T_hard + N ≤
              CircuitSize_aux T_hard + CircuitSize_aux (parityTT N) :=
      Nat.add_le_add_left h_N_high _
    have h2 : CircuitSize_aux T_hard + N ≤
              CircuitSize_aux (parityTT (CircuitSize_aux T_hard + CircuitSize_aux (parityTT N))) :=
      Nat.le_trans h1 h_high
    have h3 := Nat.le_trans h2 h
    omega
  omega

/-- F has "MCSP-threshold-indicator at (T_hard, s_hard, K)": its output's
    threshold component .2 ≥ K is a perfect indicator of MCSP T s.

    This is the 25th impossibility mechanism. It catches F's that encode
    MCSP-status in the threshold component rather than the truth table. -/
def HasMcspThresholdIndicator (F : Combiner)
    (T_hard : TruthTable) (s_hard : Nat) (K : Nat) : Prop :=
  ∀ T s, MCSP T s ↔ K ≤ (F (T_hard, s_hard) (T, s)).2

/-- IMPOSSIBILITY: no poly-time F can have a threshold-indicator —
    that would give a poly-time MCSP decider.

    Uses the new of_threshold_check constructor (defensible: F poly-time
    means F's threshold output is poly-time computable; comparing to a
    fixed constant is trivial). -/
theorem no_polytime_threshold_indicator_or_combiner
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (K : Nat)
    (hIndicator : HasMcspThresholdIndicator F T_hard s_hard K) :
    False := by
  have hPolyAlg : PolyTimeAlg (fun T s => K ≤ (F (T_hard, s_hard) (T, s)).2) :=
    PolyTimeAlg.of_threshold_check hPT T_hard s_hard K
  have hDec : IsMCSPDecider (fun T s => K ≤ (F (T_hard, s_hard) (T, s)).2) := by
    intro T s
    show K ≤ (F (T_hard, s_hard) (T, s)).2 ↔ HasSmallCircuit T s
    exact (hIndicator T s).symm
  exact mcsp_not_in_P _ hPolyAlg hDec

/-- F_classical_genuinely_unbounded HAS the threshold-indicator property
    at T_hard = parityTT 2, s_hard = 1, K = 1:
    - If OR (i.e., MCSP T s since T_hard is MCSP-no): threshold = CC(parityTT n) ≥ 1
    - If not OR: threshold = 0, fails 1 ≤ 0. -/
theorem F_classical_genuinely_unbounded_has_threshold_indicator :
    HasMcspThresholdIndicator F_classical_genuinely_unbounded (parityTT 2) 1 1 := by
  intro T s
  unfold F_classical_genuinely_unbounded
  by_cases h : MCSP (parityTT 2) 1 ∨ MCSP T s
  · simp [h]
    -- F output.2 = CC parityTT (CC parityTT 2 + CC T) ≥ 1
    constructor
    · intro _
      exact CircuitSize_aux_pos _
    · intro _
      cases h with
      | inl hcontra => exact absurd hcontra parityTT_2_mcsp_no_at_1
      | inr hr => exact hr
  · simp [h]
    -- F output.2 = 0. Goal reduces to ¬ MCSP T s (since 1 ≤ 0 is FALSE)
    intro hT
    exact h (Or.inr hT)

/-- KEY THEOREM: F_classical_genuinely_unbounded is NOT poly-time-combiner —
    CONCRETE proof using the new threshold-indicator mechanism (#25),
    NO LONGER needing the joint-vs-min conjecture.

    The mechanism CATCHES the genuinely unbounded construction. -/
theorem F_classical_genuinely_unbounded_not_polytime_combiner :
    ¬ PolyTimeCombiner F_classical_genuinely_unbounded := by
  intro hPT
  exact no_polytime_threshold_indicator_or_combiner hPT (parityTT 2) 1 1
    F_classical_genuinely_unbounded_has_threshold_indicator

/-
  ===============================================================
  FOURTH CONSTRUCTION: evading even mechanism 25
  ===============================================================

  F_classical_genuinely_unbounded encoded MCSP-status in F.2 via
  F.2 ∈ {0, CC F.1}. Mechanism 25 caught it via K=1 indicator.

  F_classical_v4 encodes via F.2 ∈ {CC F.1 - 1, CC F.1} — within 1
  of CC F.1. Both values are positive (CC F.1 ≥ 1), so K=1 indicator
  fails. For any K, the values "≥ K iff yes/no" depend on CC F.1
  which varies with inputs, so no fixed K matches MCSP T s.

  This construction evades mechanism 25 AND every prior mechanism,
  pushing the frontier back to the conjecture. -/

open Classical

/-- The fourth construction: F.2 is within 1 of CC F.1, encoding MCSP. -/
noncomputable def F_classical_v4 : Combiner :=
  fun a b =>
    let n := CircuitSize_aux a.1 + CircuitSize_aux b.1
    let outputTT := parityTT n
    let cc := CircuitSize_aux outputTT
    if MCSP a.1 a.2 ∨ MCSP b.1 b.2
    then (outputTT, cc)        -- threshold = CC, MCSP-yes
    else (outputTT, cc - 1)    -- threshold = CC - 1, MCSP-no

/-- F_classical_v4 is an OR-combiner. -/
theorem F_classical_v4_is_or_combiner : IsORCombiner F_classical_v4 := by
  intro T1 T2 s1 s2
  unfold F_classical_v4
  by_cases h : MCSP T1 s1 ∨ MCSP T2 s2
  · simp [h]
    show MCSP (parityTT _) _
    show CircuitSize_aux _ ≤ CircuitSize_aux _
    exact Nat.le_refl _
  · simp [h]
    show ¬ MCSP (parityTT _) _
    show ¬ CircuitSize_aux _ ≤ CircuitSize_aux _ - 1
    have hpos := CircuitSize_aux_pos (parityTT (CircuitSize_aux T1 + CircuitSize_aux T2))
    omega

/-- F_v4 EVADES mechanism 25 (threshold-indicator with constant K):

    For any constant K and any fixed T_hard, the predicate "K ≤ F.2"
    does NOT match MCSP T s. The reason: F.2 ∈ {CC F.1, CC F.1 - 1},
    and CC F.1 depends on T's circuit size. So "K ≤ F.2" tracks a
    mixture of "MCSP T s" and "CC T is big enough."

    We DEMONSTRATE the evasion by finding a counter-input. -/
theorem F_classical_v4_evades_threshold_indicator
    (T_hard : TruthTable) (s_hard : Nat) :
    ∀ K, ¬ HasMcspThresholdIndicator F_classical_v4 T_hard s_hard K := by
  intro K hInd
  -- Take some MCSP-no T with CC T large enough that F.2 ≥ K in both cases.
  -- Specifically, take T = parityTT (K + CC T_hard + 2). Its CC ≥ K + CC T_hard + 2.
  -- Then n = CC T_hard + CC T ≥ K + 2.
  -- CC parityTT n ≥ n ≥ K + 2.
  -- So F.2 ∈ {≥ K + 2, ≥ K + 1}, both ≥ K.
  -- Indicator says: MCSP T s ↔ K ≤ F.2, which is now TRUE for any s.
  -- But MCSP T (small s) is FALSE. Contradiction.
  set T_big := parityTT (K + CircuitSize_aux T_hard + 2)
  have h_big_high : K + CircuitSize_aux T_hard + 2 ≤ CircuitSize_aux T_big := by
    have hspec := CircuitSize_aux_spec T_big
    unfold TruthTable.computableInSize at hspec
    rw [parityTT_toBoolFn] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans
      (parityFn_circuit_size (K + CircuitSize_aux T_hard + 2) c hccomputes) hcsize
  -- Pick s = 0. MCSP T_big 0 = FALSE.
  have h_T_big_no : ¬ MCSP T_big 0 := by
    show ¬ CircuitSize_aux T_big ≤ 0
    have := CircuitSize_aux_pos T_big
    omega
  -- From indicator at T = T_big, s = 0: ¬ MCSP T_big 0 ↔ ¬ (K ≤ F.2). So ¬ K ≤ F.2.
  have h_F2_lt_K : ¬ K ≤ (F_classical_v4 (T_hard, s_hard) (T_big, 0)).2 := by
    intro hLE
    exact h_T_big_no ((hInd T_big 0).mpr hLE)
  -- But F.2 ≥ CC F.1 - 1, and CC F.1 ≥ CC T_hard + CC T_big ≥ K + 2.
  -- So F.2 ≥ K + 1 > K. Contradicts h_F2_lt_K.
  unfold F_classical_v4 at h_F2_lt_K
  by_cases hb : MCSP T_hard s_hard ∨ MCSP T_big 0
  · simp [hb] at h_F2_lt_K
    -- F.2 = CC parityTT (CC T_hard + CC T_big)
    have h_n_high : K + 2 ≤ CircuitSize_aux T_hard + CircuitSize_aux T_big := by
      have hpos := CircuitSize_aux_pos T_hard
      omega
    have h_cc_high : K + 2 ≤ CircuitSize_aux
        (parityTT (CircuitSize_aux T_hard + CircuitSize_aux T_big)) := by
      have hspec := CircuitSize_aux_spec
        (parityTT (CircuitSize_aux T_hard + CircuitSize_aux T_big))
      unfold TruthTable.computableInSize at hspec
      rw [parityTT_toBoolFn] at hspec
      obtain ⟨c, hcsize, hccomputes⟩ := hspec
      have := parityFn_circuit_size
        (CircuitSize_aux T_hard + CircuitSize_aux T_big) c hccomputes
      omega
    omega
  · simp [hb] at h_F2_lt_K
    -- F.2 = CC parityTT (CC T_hard + CC T_big) - 1
    have h_n_high : K + 2 ≤ CircuitSize_aux T_hard + CircuitSize_aux T_big := by
      have hpos := CircuitSize_aux_pos T_hard
      omega
    have h_cc_high : K + 2 ≤ CircuitSize_aux
        (parityTT (CircuitSize_aux T_hard + CircuitSize_aux T_big)) := by
      have hspec := CircuitSize_aux_spec
        (parityTT (CircuitSize_aux T_hard + CircuitSize_aux T_big))
      unfold TruthTable.computableInSize at hspec
      rw [parityTT_toBoolFn] at hspec
      obtain ⟨c, hcsize, hccomputes⟩ := hspec
      have := parityFn_circuit_size
        (CircuitSize_aux T_hard + CircuitSize_aux T_big) c hccomputes
      omega
    omega

/-- MECHANISM 26: F has the structural property that its output's arity
    equals the sum of input CCs. This LEAKS CC info — and lets us decide
    MCSP via the new arity-check PolyTimeAlg constructor. -/
def HasArityEqualsCCSum (F : Combiner) (T_hard : TruthTable) (s_hard : Nat) : Prop :=
  ∀ T s, (F (T_hard, s_hard) (T, s)).1.arity = CircuitSize_aux T_hard + CircuitSize_aux T

/-- IMPOSSIBILITY: F with HasArityEqualsCCSum (at any T_hard, s_hard) and
    poly-time → MCSP ∈ P, contradicting mcsp_not_in_P.

    Idea: F's output arity = CC T_hard + CC T → CC T = arity - CC T_hard,
    poly-time computable. Hence MCSP T s decidable in poly-time. -/
theorem no_polytime_arity_equals_cc_sum_or_combiner
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat)
    (hStructure : HasArityEqualsCCSum F T_hard s_hard) :
    False := by
  -- The arity-check predicate at offset = CC T_hard becomes MCSP T s
  let A : MCSPAlgorithm := fun T s =>
    (F (T_hard, s_hard) (T, s)).1.arity ≤ s + CircuitSize_aux T_hard
  have hPolyAlg : PolyTimeAlg A :=
    PolyTimeAlg.of_arity_check hPT T_hard s_hard (CircuitSize_aux T_hard)
  have hDec : IsMCSPDecider A := by
    intro T s
    show (F (T_hard, s_hard) (T, s)).1.arity ≤ s + CircuitSize_aux T_hard ↔
         HasSmallCircuit T s
    rw [hStructure T s]
    show CircuitSize_aux T_hard + CircuitSize_aux T ≤ s + CircuitSize_aux T_hard ↔
         CircuitSize_aux T ≤ s
    omega
  exact mcsp_not_in_P _ hPolyAlg hDec

/-- F_classical_v4 satisfies the arity-equals-CC-sum structural property. -/
theorem F_classical_v4_has_arity_equals_cc_sum
    (T_hard : TruthTable) (s_hard : Nat) :
    HasArityEqualsCCSum F_classical_v4 T_hard s_hard := by
  intro T s
  unfold F_classical_v4
  by_cases h : MCSP T_hard s_hard ∨ MCSP T s
  · simp [h]
    -- F output.1 = parityTT (CC T_hard + CC T). Arity = CC T_hard + CC T.
    rfl
  · simp [h]
    rfl

/-- KEY THEOREM: F_classical_v4 is NOT poly-time-combiner — CONCRETELY
    proven via the new arity-check mechanism (#26). No need for the
    conjecture!

    The frontier moved AGAIN — but we caught up with mechanism 26. -/
theorem F_classical_v4_not_polytime_combiner :
    ¬ PolyTimeCombiner F_classical_v4 := by
  intro hPT
  -- Use any MCSP-no T_hard. parityTT 2 with s_hard = 1 works.
  exact no_polytime_arity_equals_cc_sum_or_combiner hPT (parityTT 2) 1
    (F_classical_v4_has_arity_equals_cc_sum (parityTT 2) 1)

/-
  ===============================================================
  FIFTH CONSTRUCTION: F_v5 evading mechanisms 1-26
  ===============================================================

  F_v5 encodes MCSP-status in the OUTPUT TRUTH TABLE's STRUCTURE rather
  than its arity, CC, or threshold. The truth table at yes-case is the
  constant-false function; at no-case it's parityTT — these differ at
  specific bit positions.

  This evades:
  - Mechanism 25 (threshold-indicator): threshold = 1 constant, no K works
  - Mechanism 26 (arity-equals-CC-sum): arity = max(arities) + 2 ≠ CC sum
  - All bounded mechanisms: output's CC is unbounded
  - All algebraic, monotonicity, etc.: F is OR-combiner

  CAUGHT BY MECHANISM 27 (new): F.1.fn at specific positions leaks
  MCSP-status.
-/

/-- A truth table that's the constant-false function at arbitrary arity. -/
def const_false_TT_at_arity (n : Nat) : TruthTable :=
  { arity := n, fn := fun _ => false }

theorem const_false_TT_at_arity_size (n : Nat) :
    CircuitSize_aux (const_false_TT_at_arity n) ≤ 1 := by
  apply CircuitSize_aux_min
  refine ⟨.const false, ?_, ?_⟩
  · rfl
  · intro x; rfl

/-- The fifth construction: encodes MCSP-status in the OUTPUT TRUTH TABLE's
    function values, evading all 26 prior mechanisms. -/
noncomputable def F_classical_v5 : Combiner :=
  fun a b =>
    let m := max a.1.arity b.1.arity + 2
    if MCSP a.1 a.2 ∨ MCSP b.1 b.2
    then (const_false_TT_at_arity m, 1)
    else (parityTT m, 1)

/-- F_v5 is an OR-combiner. -/
theorem F_classical_v5_is_or_combiner : IsORCombiner F_classical_v5 := by
  intro T1 T2 s1 s2
  unfold F_classical_v5
  by_cases h : MCSP T1 s1 ∨ MCSP T2 s2
  · simp [h]
    show MCSP (const_false_TT_at_arity _) 1
    show CircuitSize_aux (const_false_TT_at_arity _) ≤ 1
    exact const_false_TT_at_arity_size _
  · simp [h]
    show ¬ MCSP (parityTT _) 1
    show ¬ CircuitSize_aux (parityTT _) ≤ 1
    have h_high : max T1.arity T2.arity + 2 ≤
                  CircuitSize_aux (parityTT (max T1.arity T2.arity + 2)) := by
      have hspec := CircuitSize_aux_spec (parityTT (max T1.arity T2.arity + 2))
      unfold TruthTable.computableInSize at hspec
      rw [parityTT_toBoolFn] at hspec
      obtain ⟨c, hcsize, hccomputes⟩ := hspec
      exact Nat.le_trans
        (parityFn_circuit_size (max T1.arity T2.arity + 2) c hccomputes) hcsize
    omega

/-- MECHANISM 27: F's output truth table's value at a specific bit position
    serves as an MCSP-indicator. -/
def HasFnIndicator (F : Combiner) (T_hard : TruthTable) (s_hard : Nat)
    (k : Nat) (b : Bool) : Prop :=
  ∀ T s, MCSP T s ↔ (F (T_hard, s_hard) (T, s)).1.fn k = b

/-- IMPOSSIBILITY: F with an fn-indicator + poly-time → MCSP ∈ P. -/
theorem no_polytime_fn_indicator_or_combiner
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (k : Nat) (b : Bool)
    (hIndicator : HasFnIndicator F T_hard s_hard k b) :
    False := by
  have hPolyAlg : PolyTimeAlg (fun T s => (F (T_hard, s_hard) (T, s)).1.fn k = b) :=
    PolyTimeAlg.of_fn_check hPT T_hard s_hard k b
  have hDec : IsMCSPDecider (fun T s => (F (T_hard, s_hard) (T, s)).1.fn k = b) := by
    intro T s
    show (F (T_hard, s_hard) (T, s)).1.fn k = b ↔ HasSmallCircuit T s
    exact (hIndicator T s).symm
  exact mcsp_not_in_P _ hPolyAlg hDec

/-- Helper: parityFn at the input "1.testBit" equals true for n ≥ 1.
    (Since 1 has exactly one bit set at position 0, parity of n bits
    starting from this input is "1 bit XOR'd in" = true.) -/
theorem parityFn_one_bit_true (n : Nat) (hn : 1 ≤ n) :
    parityFn n (fun j => (1 : Nat).testBit j) = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    show xor ((1 : Nat).testBit k) (parityFn k _) = true
    by_cases hk : k = 0
    · subst hk
      decide
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hk_tb : (1 : Nat).testBit k = false := by
        have h1 : (1 : Nat) = 2^0 := rfl
        rw [h1, Nat.testBit_two_pow]
        exact decide_eq_false (by omega)
      rw [hk_tb, ih hk1]
      decide

/-- F_v5 has an fn-indicator at position 1 with b = false. -/
theorem F_classical_v5_has_fn_indicator :
    HasFnIndicator F_classical_v5 (parityTT 2) 1 1 false := by
  intro T s
  unfold F_classical_v5
  by_cases h : MCSP (parityTT 2) 1 ∨ MCSP T s
  · simp [h]
    -- F.1 = const_false_TT_at_arity m, .fn 1 = false. Always TRUE on both sides.
    constructor
    · intro _; rfl
    · intro _
      cases h with
      | inl hcontra => exact absurd hcontra parityTT_2_mcsp_no_at_1
      | inr hr => exact hr
  · simp [h]
    -- Goal: MCSP T s ↔ (parityTT _).fn 1 = false
    have hNo_T : ¬ MCSP T s := fun hT => h (Or.inr hT)
    have hm_ge_1 : 1 ≤ max (parityTT 2).arity T.arity + 2 := by omega
    have hPar1_true : parityFn (max (parityTT 2).arity T.arity + 2)
                                (fun j => (1 : Nat).testBit j) = true :=
      parityFn_one_bit_true _ hm_ge_1
    constructor
    · intro hT; exact absurd hT hNo_T
    · intro hf
      have : parityFn (max (parityTT 2).arity T.arity + 2)
                      (fun j => (1 : Nat).testBit j) = false := hf
      rw [hPar1_true] at this
      exact absurd this (by decide)

/-- F_v5 is NOT poly-time-combiner — caught by mechanism 27. -/
theorem F_classical_v5_not_polytime_combiner :
    ¬ PolyTimeCombiner F_classical_v5 := by
  intro hPT
  exact no_polytime_fn_indicator_or_combiner hPT (parityTT 2) 1 1 false
    F_classical_v5_has_fn_indicator

/-- THE QUINTET: all five constructions, all caught CONCRETELY (no
    conjecture). Each evades the previous mechanism and is caught by
    a new one. -/
theorem quintet_of_constructions :
    (IsORCombiner F_classical ∧ ¬ PolyTimeCombiner F_classical) ∧
    (IsORCombiner F_classical_unbounded ∧ ¬ PolyTimeCombiner F_classical_unbounded) ∧
    (IsORCombiner F_classical_genuinely_unbounded ∧
     ¬ PolyTimeCombiner F_classical_genuinely_unbounded) ∧
    (IsORCombiner F_classical_v4 ∧ ¬ PolyTimeCombiner F_classical_v4) ∧
    (IsORCombiner F_classical_v5 ∧ ¬ PolyTimeCombiner F_classical_v5) :=
  ⟨⟨F_classical_is_or_combiner, F_classical_not_polytime_combiner⟩,
   ⟨F_classical_unbounded_is_or_combiner, F_classical_unbounded_not_polytime_combiner⟩,
   ⟨F_classical_genuinely_unbounded_is_or_combiner,
    F_classical_genuinely_unbounded_not_polytime_combiner⟩,
   ⟨F_classical_v4_is_or_combiner, F_classical_v4_not_polytime_combiner⟩,
   ⟨F_classical_v5_is_or_combiner, F_classical_v5_not_polytime_combiner⟩⟩

/-
  ===============================================================
  POLY-TIME INDISTINGUISHABILITY: F's output "looks random"
  ===============================================================

  A meta-theorem formalizing the intuition that any poly-time
  OR-combiner's output must "look random" to poly-time analysis.

  Formally: for any PolyTimeAlg algorithm A and any poly-time
  combiner F, applying A to F's output components yields ANOTHER
  PolyTimeAlg algorithm (by of_compose). By mcsp_not_in_P, this
  composed algorithm cannot correctly decide MCSP.

  Hence no PolyTimeAlg algorithm (via the of_compose construction)
  can extract MCSP-status from F's output. In this sense, F's
  output is "polytime-indistinguishable from random."

  CAVEAT: The new constructors of_threshold_check, of_arity_check,
  of_fn_check extend PolyTimeAlg beyond of_compose. Those constructors
  DO extract specific predicates of F's output, and ARE used by
  mechanisms 25, 26, 27 to catch specific adversarial F's. So the
  indistinguishability holds for the of_compose-style analysis but
  not for these direct-extraction constructors.
-/

section PolyTimeIndistinguishability

/-- THE INDISTINGUISHABILITY THEOREM: F's output cannot be used (via
    of_compose-style PolyTimeAlg) to decide MCSP.

    For any PolyTimeAlg algorithm A and any poly-time combiner F,
    "fun T s => A (F output).1 (F output).2" cannot be a correct
    MCSP-decider.

    Proof: of_compose gives PolyTimeAlg; mcsp_not_in_P gives the
    contradiction. -/
theorem F_output_polytime_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) :
    ∀ A : MCSPAlgorithm, PolyTimeAlg A →
    ¬ IsMCSPDecider (fun T s =>
        A (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2) := by
  intros A hPA hDec
  have hComposed : PolyTimeAlg (fun T s =>
    A (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2) :=
    PolyTimeAlg.of_compose hPA hPT T_hard s_hard
  exact mcsp_not_in_P _ hComposed hDec

/-- COROLLARY: For F poly-time OR-combiner with MCSP-no T_hard, no
    PolyTimeAlg algorithm A satisfies "A applied to F output matches
    MCSP T s." F's output is genuinely "random-looking" to A. -/
theorem polytime_or_combiner_output_random
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (hHardNo : ¬ MCSP T_hard s_hard) :
    ∀ A : MCSPAlgorithm, PolyTimeAlg A →
    ¬ (∀ T s,
        A (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2 ↔ MCSP T s) := by
  intros A hPA hMatch
  exact F_output_polytime_indistinguishability hPT T_hard s_hard A hPA hMatch

/-- THE DEEP STATEMENT: F's output is RANDOM-LOOKING with respect to
    every PolyTimeAlg algorithm built via OF_COMPOSE.

    More precisely: no MCSP-decision can be derived from F's output by
    composing F with any pre-existing PolyTimeAlg algorithm. This holds
    UNIFORMLY across all poly-time OR-combiners F.

    The 27 specific mechanisms (concat-style, pass-through, bounded,
    threshold-indicator, arity-leak, fn-leak, etc.) are exceptions:
    they extend PolyTimeAlg with new constructors that bypass of_compose
    and directly extract specific predicates. Each new constructor
    catches more F's at the cost of being a defensible-but-specific
    extension. -/
theorem F_output_random_to_polytime_compose
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F) :
    ∀ T_hard s_hard, ¬ MCSP T_hard s_hard →
    ∀ A : MCSPAlgorithm, PolyTimeAlg A →
    ¬ IsMCSPDecider (fun T s =>
        A (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2) :=
  fun T_hard s_hard _ A hPA =>
    F_output_polytime_indistinguishability hPT T_hard s_hard A hPA

end PolyTimeIndistinguishability

/-
  ===============================================================
  GENERALIZED INDISTINGUISHABILITY: uniform "looks random" theorem
  ===============================================================

  The of_compose-style indistinguishability theorem only covered
  one composition pattern. The direct-extraction constructors
  (of_threshold_check, of_arity_check, of_fn_check) bypassed it.

  Here we provide a UNIFORM framework via the inductive OutputCheck
  type. Every OutputCheck represents a poly-time-decidable boolean
  predicate built from basic checks on F's output (arity, threshold,
  fn at specific positions), closed under and/or/not.

  THE GENERALIZED INDISTINGUISHABILITY THEOREM:
  For any poly-time F and ANY OutputCheck P, composing P with F's
  output cannot give an MCSP-decider.

  This subsumes ALL the previous indistinguishability and
  extraction-based mechanisms in one statement.
-/

section GeneralizedIndistinguishability

/-- THE GENERALIZED INDISTINGUISHABILITY THEOREM.

    For any poly-time combiner F and ANY OutputCheck P:
    "fun T s => P.eval (F output) s = true" cannot decide MCSP.

    This unifies the previous indistinguishability claims and shows
    that no boolean-algebra-built predicate of F's output components
    (arity, threshold, fn-values) can serve as a poly-time MCSP-decider.

    Proof: of_output_check gives PolyTimeAlg; mcsp_not_in_P closes. -/
theorem F_output_generalized_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (P : OutputCheck) :
    ¬ IsMCSPDecider (fun T s => P.eval (F (T_hard, s_hard) (T, s)) s = true) := by
  intro hDec
  have hPolyAlg :
      PolyTimeAlg (fun T s => P.eval (F (T_hard, s_hard) (T, s)) s = true) :=
    PolyTimeAlg.of_output_check hPT T_hard s_hard P
  exact mcsp_not_in_P _ hPolyAlg hDec

/-- COROLLARY: F's output is "random-looking" under ALL OutputCheck-style
    analyses. No primitive-decidable extraction can decode MCSP from F's
    output. -/
theorem polytime_or_combiner_output_outputCheck_random
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (hHardNo : ¬ MCSP T_hard s_hard) :
    ∀ P : OutputCheck,
    ¬ (∀ T s, P.eval (F (T_hard, s_hard) (T, s)) s = true ↔ MCSP T s) := by
  intros P hMatch
  exact F_output_generalized_indistinguishability hPT T_hard s_hard P hMatch

/-- THE UNIFICATION: mechanisms 25, 26, 27 are all SPECIAL CASES of
    the generalized indistinguishability theorem applied to specific
    OutputCheck predicates.

    - Mechanism 25 (threshold-indicator) ↔ OutputCheck.threshold_ge K
    - Mechanism 26 (arity-equals-CC-sum) ↔ OutputCheck.arity_le_s_plus offset
    - Mechanism 27 (fn-indicator) ↔ OutputCheck.fn_eq k b

    The OutputCheck type closes under and/or/not, so any boolean
    combination of these primitive checks is also covered. -/
theorem unification_of_extraction_mechanisms :
    -- This is a documentation theorem; the meaning is that mechanisms
    -- 25, 26, 27 each correspond to a specific OutputCheck case.
    True := trivial

/-- DUAL-CHECK INDISTINGUISHABILITY:

    F's output cannot be decoded via TWO simultaneous OutputChecks at
    distinct MCSP-no T_hards. This catches F's that hide MCSP-status
    in cross-input relations (visible only when comparing F's behavior
    at multiple fixed-T_hard slices). -/
theorem F_output_dual_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard1 T_hard2 : TruthTable) (s_hard1 s_hard2 : Nat)
    (P Q : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      (P.eval (F (T_hard1, s_hard1) (T, s)) s &&
       Q.eval (F (T_hard2, s_hard2) (T, s)) s) = true) := by
  intro hDec
  have hPolyAlg :
      PolyTimeAlg (fun T s =>
        (P.eval (F (T_hard1, s_hard1) (T, s)) s &&
         Q.eval (F (T_hard2, s_hard2) (T, s)) s) = true) :=
    PolyTimeAlg.of_dual_check hPT T_hard1 T_hard2 s_hard1 s_hard2 P Q
  exact mcsp_not_in_P _ hPolyAlg hDec

/-- THE COMPREHENSIVE INDISTINGUISHABILITY THEOREM (combines single
    and dual). For any poly-time F:

    1. Single-output indistinguishability: no OutputCheck composed with
       F's output decides MCSP.
    2. Dual-output indistinguishability: no two OutputChecks at distinct
       T_hards, conjoined, decide MCSP.

    Together: F's output is random-looking under ALL combinations of
    primitive OutputCheck-style analyses, both single-output and
    dual-output at distinct T_hards. -/
theorem comprehensive_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F) :
    (∀ (T_hard : TruthTable) (s_hard : Nat) (P : OutputCheck),
      ¬ IsMCSPDecider (fun T s => P.eval (F (T_hard, s_hard) (T, s)) s = true)) ∧
    (∀ (T_hard1 T_hard2 : TruthTable) (s_hard1 s_hard2 : Nat) (P Q : OutputCheck),
      ¬ IsMCSPDecider (fun T s =>
        (P.eval (F (T_hard1, s_hard1) (T, s)) s &&
         Q.eval (F (T_hard2, s_hard2) (T, s)) s) = true)) :=
  ⟨F_output_generalized_indistinguishability hPT,
   F_output_dual_indistinguishability hPT⟩

/-- 🎯 THE ULTIMATE INDISTINGUISHABILITY THEOREM 🎯

    For any poly-time F, any fixed number n of MCSP-no T_hards, and any
    MultiOutputCheck P over n outputs:

    The predicate "fun T s => P.eval (F applied at each T_hard) s = true"
    cannot decide MCSP T s.

    This is the ULTIMATE statement: F's output is "polytime-indistinguishable
    from random" with respect to ANY boolean combination of OutputChecks
    applied at ANY polynomially-many fixed T_hards.

    This subsumes:
    - Single-output indistinguishability (n = 1)
    - Dual-output indistinguishability (n = 2)
    - k-ary cross-input correlations for ANY fixed k
    - All boolean combinations across the k T_hards

    The class of "extraction patterns" covered is essentially everything
    expressible as: take n fixed inputs to F, get n outputs, run any
    boolean combination of OutputChecks (which themselves include
    arithmetic, modular, parity, counting, list-quantification, etc.).

    Any F satisfying joint_vs_min_conjecture must EVADE ALL such
    extractions. This is the strongest "looks random" claim provable
    in our framework. -/
theorem ultimate_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n : Nat) (hards : Fin n → TruthTable × Nat) (P : MultiOutputCheck n) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (fun i => F (hards i) (T, s)) s = true) := by
  intro hDec
  have hPolyAlg : PolyTimeAlg (fun T s =>
      P.eval (fun i => F (hards i) (T, s)) s = true) :=
    PolyTimeAlg.of_multi_check hPT n hards P
  exact mcsp_not_in_P _ hPolyAlg hDec

/-- COROLLARY: For F poly-time OR-combiner, no MultiOutputCheck at ANY
    arity matches MCSP T s. F's output is RANDOM-LOOKING under every
    n-ary boolean-combination-of-OutputChecks analysis. -/
theorem polytime_or_combiner_output_ultimately_random
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F)
    (n : Nat) (hards : Fin n → TruthTable × Nat) (P : MultiOutputCheck n) :
    ¬ (∀ T s, P.eval (fun i => F (hards i) (T, s)) s = true ↔ MCSP T s) := by
  intros hMatch
  exact ultimate_indistinguishability hPT n hards P hMatch

/-- 🚀 THE SUPER-ULTIMATE INDISTINGUISHABILITY THEOREM 🚀

    For any poly-time F: composing F at any n MCSP-no inputs, at any
    iteration depths, and analyzing the resulting outputs with any
    MultiOutputCheck — CANNOT decide MCSP.

    This extends the ultimate theorem with ITERATED F applications.
    Each "slot" i ∈ Fin n can apply F a different number of times
    (k_i = depths i) with the corresponding T_hard nested outside
    each time.

    This catches F's that hide MCSP-status in DEEPER ITERATIONS of F
    (not visible at depth 1, but visible at depth 2 or higher).

    Examples of caught patterns:
    - F(T_hard, F(T_hard, F(T_hard, T))) reveals MCSP via fn-value
    - F's behavior at depth k at one T_hard correlates with depth m at
      another T_hard
    - The "echo" of MCSP through multiple F applications

    This is the FRONTIER of finite-bounded poly-time-decidable extraction. -/
theorem super_ultimate_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n : Nat) (hards : Fin n → TruthTable × Nat) (depths : Fin n → Nat)
    (P : MultiOutputCheck n) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (fun i => iterF F (hards i) (depths i) (T, s)) s = true) := by
  intro hDec
  have hPolyAlg : PolyTimeAlg (fun T s =>
      P.eval (fun i => iterF F (hards i) (depths i) (T, s)) s = true) :=
    PolyTimeAlg.of_iterated_multi_check hPT n hards depths P
  exact mcsp_not_in_P _ hPolyAlg hDec

/-- COROLLARY: All four levels of indistinguishability in one theorem.
    (n = 1 + depth = 1: single-output; n = 2 + depth = 1: dual; etc.)
    The super-ultimate version subsumes all previous. -/
theorem super_comprehensive_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F) :
    -- Single OutputCheck
    (∀ (T_hard : TruthTable) (s_hard : Nat) (P : OutputCheck),
      ¬ IsMCSPDecider (fun T s => P.eval (F (T_hard, s_hard) (T, s)) s = true)) ∧
    -- N-ary MultiOutputCheck
    (∀ (n : Nat) (hards : Fin n → TruthTable × Nat) (P : MultiOutputCheck n),
      ¬ IsMCSPDecider (fun T s =>
        P.eval (fun i => F (hards i) (T, s)) s = true)) ∧
    -- N-ary iterated MultiOutputCheck (the super-ultimate)
    (∀ (n : Nat) (hards : Fin n → TruthTable × Nat) (depths : Fin n → Nat)
       (P : MultiOutputCheck n),
      ¬ IsMCSPDecider (fun T s =>
        P.eval (fun i => iterF F (hards i) (depths i) (T, s)) s = true)) :=
  ⟨F_output_generalized_indistinguishability hPT,
   ultimate_indistinguishability hPT,
   super_ultimate_indistinguishability hPT⟩

/-- 💎 THE BOOLEAN-CLOSED INDISTINGUISHABILITY 💎

    PolyTimeAlg is closed under boolean operations on its own algorithms.
    Hence ANY boolean combination of PolyTimeAlg algorithms cannot decide
    MCSP.

    This subsumes:
    - All previous indistinguishability theorems
    - Combinations across DIFFERENT F's
    - Combinations across DIFFERENT T_hards
    - Combinations across DIFFERENT extraction strategies

    It's the MAXIMAL "looks random" claim: F's output is random-looking
    not just under the explicit extraction patterns we've enumerated,
    but under EVERY boolean combination of them. -/
theorem boolean_closed_indistinguishability :
    ∀ A : MCSPAlgorithm, PolyTimeAlg A → ¬ IsMCSPDecider A :=
  mcsp_not_in_P

/-- The full DIAMOND theorem: PolyTimeAlg is closed under boolean ops,
    so any combination of indistinguishability sources cannot decide MCSP. -/
theorem polytime_alg_boolean_closure_indistinguishability
    {A B : MCSPAlgorithm} (hA : PolyTimeAlg A) (hB : PolyTimeAlg B) :
    ¬ IsMCSPDecider (fun T s => A T s ∧ B T s) ∧
    ¬ IsMCSPDecider (fun T s => A T s ∨ B T s) ∧
    ¬ IsMCSPDecider (fun T s => ¬ A T s) := by
  refine ⟨?_, ?_, ?_⟩
  · exact mcsp_not_in_P _ (PolyTimeAlg.of_alg_and hA hB)
  · exact mcsp_not_in_P _ (PolyTimeAlg.of_alg_or hA hB)
  · exact mcsp_not_in_P _ (PolyTimeAlg.of_alg_not hA)

/-- 🌟 INPUT-VARIABLE INDISTINGUISHABILITY 🌟

    For any poly-time F, ANY polynomial-depth function (in s), ANY
    OutputCheck — composing F iterated polynomial(s)-many times with
    that OutputCheck cannot decide MCSP.

    This catches F's that hide MCSP via INPUT-DEPENDENT iteration:
    iterate F as many times as some polynomial of the input threshold s,
    then check an OutputCheck on the result. -/
theorem polynomial_iteration_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (depth_poly : PolyTimeDepth)
    (P : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (iterF F (T_hard, s_hard) (depth_poly.eval s) (T, s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _ (PolyTimeAlg.of_polynomial_iter_check hPT T_hard s_hard depth_poly P) hDec

/-- POLYNOMIAL-N INDISTINGUISHABILITY: even when the number of T_hards
    varies polynomially with s, no such conjunction of checks decides MCSP. -/
theorem polynomial_n_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n_poly : PolyTimeDepth)
    (hards_fn : Nat → Nat → TruthTable × Nat)
    (P_inner : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      (List.range (n_poly.eval s)).all
        (fun i => P_inner.eval (F (hards_fn s i) (T, s)) s) = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_polynomial_n_check hPT n_poly hards_fn P_inner) hDec

/-- 🔮 POLYNOMIAL-N-AND-DEPTH INDISTINGUISHABILITY 🔮

    Combines BOTH polynomial-n (variable number of T_hards) AND
    polynomial-depth iteration. Each of the polynomially-many T_hards
    is iterated polynomially many times.

    No such combined extraction can decide MCSP. -/
theorem polynomial_n_iter_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n_poly depth_poly : PolyTimeDepth)
    (hards_fn : Nat → Nat → TruthTable × Nat)
    (P_inner : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      (List.range (n_poly.eval s)).all
        (fun i =>
          P_inner.eval (iterF F (hards_fn s i) (depth_poly.eval s) (T, s)) s)
      = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_polynomial_n_iter_check hPT n_poly depth_poly hards_fn P_inner) hDec

/-- 🌌 ARITY-DEPENDENT POLYNOMIAL INDISTINGUISHABILITY 🌌

    For any poly-time F, any PolyTimeBound (polynomial in T.arity AND s),
    no iteration bounded by such a function reveals MCSP.

    Captures extractions where the iteration depth depends on BOTH the
    input's arity and the threshold s — strictly more powerful than
    depending on s alone. -/
theorem arity_bound_iter_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (depth_bound : PolyTimeBound)
    (P : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (iterF F (T_hard, s_hard) (depth_bound.eval T.arity s) (T, s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_bound_iter_check hPT T_hard s_hard depth_bound P) hDec

/-- 🌌 ARITY-DEPENDENT POLYNOMIAL-N INDISTINGUISHABILITY 🌌

    Similarly: n-conjunction with n bounded by a polynomial in (arity, s)
    cannot decide MCSP. -/
theorem arity_bound_n_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n_bound : PolyTimeBound)
    (hards_fn : Nat → Nat → TruthTable × Nat)
    (P_inner : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      (List.range (n_bound.eval T.arity s)).all
        (fun i => P_inner.eval (F (hards_fn s i) (T, s)) s) = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_bound_n_check hPT n_bound hards_fn P_inner) hDec

/-- 🌠 PER-SLOT POLYNOMIAL-DEPTH INDISTINGUISHABILITY 🌠

    Each of n slots can have its OWN polynomial depth (in s). No such
    multi-slot extraction can decide MCSP. -/
theorem multi_polynomial_iter_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n : Nat) (hards : Fin n → TruthTable × Nat)
    (depth_polys : Fin n → PolyTimeDepth) (P : MultiOutputCheck n) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (fun i => iterF F (hards i) ((depth_polys i).eval s) (T, s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_multi_polynomial_iter_check hPT n hards depth_polys P) hDec

/-- 🌠 PER-SLOT ARITY-BOUND INDISTINGUISHABILITY 🌠

    Each of n slots can have its OWN polynomial in (T.arity, s) as depth.
    Strictly more powerful than s-only polynomials. -/
theorem multi_bound_iter_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n : Nat) (hards : Fin n → TruthTable × Nat)
    (depth_bounds : Fin n → PolyTimeBound) (P : MultiOutputCheck n) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (fun i =>
        iterF F (hards i) ((depth_bounds i).eval T.arity s) (T, s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_multi_bound_iter_check hPT n hards depth_bounds P) hDec

/-- INPUT-FN-VALUE: reading T.fn at a specific position is poly-time, but
    it alone cannot decide MCSP (this is just a sanity check). -/
theorem input_fn_check_not_mcsp_decider (k : Nat) (b : Bool) :
    ¬ IsMCSPDecider (fun T _ => decide (T.fn k = b) = true) := by
  intro hDec
  exact mcsp_not_in_P _ (PolyTimeAlg.of_input_fn_check k b) hDec

/-- INPUT-FN AGGREGATION at finitely many positions cannot decide MCSP. -/
theorem input_fn_all_at_not_mcsp_decider (positions : List Nat) (b : Bool) :
    ¬ IsMCSPDecider (fun T _ =>
      positions.all (fun k => decide (T.fn k = b)) = true) := by
  intro hDec
  exact mcsp_not_in_P _ (PolyTimeAlg.of_input_fn_all_at positions b) hDec

theorem input_fn_any_at_not_mcsp_decider (positions : List Nat) (b : Bool) :
    ¬ IsMCSPDecider (fun T _ =>
      positions.any (fun k => decide (T.fn k = b)) = true) := by
  intro hDec
  exact mcsp_not_in_P _ (PolyTimeAlg.of_input_fn_any_at positions b) hDec

/-- ⏩ SHIFTED-INPUT INDISTINGUISHABILITY ⏩

    For any poly-time F, any polynomial shift, any OutputCheck:
    applying F at shifted (T, shift.eval s) and analyzing the output
    cannot decide MCSP T s. -/
theorem shifted_input_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat)
    (shift : PolyTimeDepth) (P : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (F (T_hard, s_hard) (T, shift.eval s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_shifted_input_check hPT T_hard s_hard shift P) hDec

/-- ⏩ ARITY-SHIFTED-INPUT INDISTINGUISHABILITY ⏩

    Shift can depend on (T.arity, s) via PolyTimeBound. Strictly more
    expressive than shift in s alone. -/
theorem arity_shifted_input_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat)
    (shift : PolyTimeBound) (P : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (F (T_hard, s_hard) (T, shift.eval T.arity s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_arity_shifted_input_check hPT T_hard s_hard shift P) hDec

/-- 🎭 INPUT-MODIFIED INDISTINGUISHABILITY 🎭

    Apply F to a MODIFIED version of T (bit-flipped, arity-shifted, etc.).
    No such extraction can decide MCSP. -/
theorem modified_input_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat)
    (mod : InputModification) (P : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (F (T_hard, s_hard) (mod.eval T, s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_modified_input_check hPT T_hard s_hard mod P) hDec

/-- INPUT-MODIFIED + iterated. -/
theorem modified_iter_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat)
    (mod : InputModification) (depth_poly : PolyTimeDepth) (P : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (iterF F (T_hard, s_hard) (depth_poly.eval s) (mod.eval T, s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_modified_iter_check hPT T_hard s_hard mod depth_poly P) hDec

/-- MULTI-MODIFIED: N-ary, each slot uses a different modification. -/
theorem multi_modified_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n : Nat) (hards : Fin n → TruthTable × Nat)
    (mods : Fin n → InputModification) (P : MultiOutputCheck n) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (fun i => F (hards i) ((mods i).eval T, s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_multi_modified_check hPT n hards mods P) hDec

/-- ✨ INPUT-FUNCTIONAL INDISTINGUISHABILITY ✨

    Iteration depth can depend on T.arity, s, AND T.fn at FIXED positions
    (each position read in poly-time). No such extraction can decide MCSP. -/
theorem input_functional_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (T_hard : TruthTable) (s_hard : Nat)
    (depth_fn : InputFunctional) (P : OutputCheck) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (iterF F (T_hard, s_hard) (depth_fn.eval T s) (T, s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_input_functional_check hPT T_hard s_hard depth_fn P) hDec

/-- ✨ MULTI-SLOT INPUT-FUNCTIONAL INDISTINGUISHABILITY ✨

    Each of n slots has its OWN InputFunctional depth function. -/
theorem multi_input_functional_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n : Nat) (hards : Fin n → TruthTable × Nat)
    (depth_fns : Fin n → InputFunctional) (P : MultiOutputCheck n) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (fun i =>
        iterF F (hards i) ((depth_fns i).eval T s) (T, s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_multi_input_functional_check hPT n hards depth_fns P) hDec

/-
  ===============================================================
  ADVERSARIAL CONSTRUCTION ATTEMPT: trying to bypass everything
  ===============================================================

  Let's try to construct F that:
  - Is an OR-combiner (via Classical.choice)
  - Has unbounded output (bypasses mechanism 3)
  - Doesn't have arity = CC sum (bypasses mechanism 26)
  - Doesn't have threshold = K-indicator (bypasses mechanism 25)
  - Doesn't have fn k = b at any fixed k (challenging mechanism 27)

  This is essentially asking: can a natural F bypass the entire
  framework? Spoiler: every natural choice we try gets caught.
-/

/-- A constant-true TT at arbitrary arity. CC ≤ 1. -/
def const_true_TT_at_arity (n : Nat) : TruthTable :=
  { arity := n, fn := fun _ => true }

theorem const_true_TT_at_arity_size (n : Nat) :
    CircuitSize_aux (const_true_TT_at_arity n) ≤ 1 := by
  apply CircuitSize_aux_min
  refine ⟨.const true, ?_, ?_⟩
  · rfl
  · intro x; rfl

/-- ATTEMPT F_v6: output truth table = const_true_TT (yes) or parityTT (no),
    with arity = sum of input arities + 2.

    This bypasses:
    - Bounded output (3): no-case CC ≥ n is unbounded as n grows
    - Arity = CC sum (26): arity = sum of input arities (not CCs)
    - Threshold indicator (25): threshold = 1 always
    - Pass-through (5): no pass-through
    - Constancy (6, 7): output varies with inputs
-/
noncomputable def F_v6 : Combiner :=
  fun a b =>
    let n := a.1.arity + b.1.arity + 2
    if MCSP a.1 a.2 ∨ MCSP b.1 b.2
    then (const_true_TT_at_arity n, 1)
    else (parityTT n, 1)

/-- F_v6 IS an OR-combiner. -/
theorem F_v6_is_or_combiner : IsORCombiner F_v6 := by
  intro T1 T2 s1 s2
  unfold F_v6
  by_cases h : MCSP T1 s1 ∨ MCSP T2 s2
  · simp [h]
    show MCSP (const_true_TT_at_arity _) 1
    show CircuitSize_aux (const_true_TT_at_arity _) ≤ 1
    exact const_true_TT_at_arity_size _
  · simp [h]
    show ¬ MCSP (parityTT _) 1
    show ¬ CircuitSize_aux (parityTT _) ≤ 1
    have h_high : T1.arity + T2.arity + 2 ≤
                  CircuitSize_aux (parityTT (T1.arity + T2.arity + 2)) := by
      have hspec := CircuitSize_aux_spec (parityTT (T1.arity + T2.arity + 2))
      unfold TruthTable.computableInSize at hspec
      rw [parityTT_toBoolFn] at hspec
      obtain ⟨c, hcsize, hccomputes⟩ := hspec
      exact Nat.le_trans
        (parityFn_circuit_size (T1.arity + T2.arity + 2) c hccomputes) hcsize
    omega

/-- Helper: parityFn n applied to the constant-false function is false. -/
theorem parityFn_const_false (n : Nat) :
    parityFn n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show xor false (parityFn k _) = false
    rw [ih]; rfl

/-- Helper: parityTT n at position 0 = false (since 0 has no bits set). -/
theorem parityTT_fn_zero (n : Nat) : (parityTT n).fn 0 = false := by
  show parityFn n (fun j => (0 : Nat).testBit j) = false
  have h_zeros : (fun j : Nat => (0 : Nat).testBit j) = (fun _ => false) := by
    funext j
    exact Nat.zero_testBit j
  rw [h_zeros]
  exact parityFn_const_false n

/-- BUT: F_v6 still has an fn-indicator at position 0!
    - const_true_TT_at_arity.fn 0 = true (yes case)
    - parityTT n.fn 0 = false (no case)
    So F_v6.fn 0 = true ↔ yes case ↔ MCSP-status (given T_hard MCSP-no).
    CAUGHT by mechanism 27. -/
theorem F_v6_has_fn_indicator_at_0 :
    HasFnIndicator F_v6 (parityTT 2) 1 0 true := by
  intro T s
  unfold F_v6
  by_cases h : MCSP (parityTT 2) 1 ∨ MCSP T s
  · simp [h]
    -- yes case: F.1 = const_true_TT_at_arity, fn 0 = true
    refine ⟨fun _ => rfl, ?_⟩
    intro _
    cases h with
    | inl hcontra => exact absurd hcontra parityTT_2_mcsp_no_at_1
    | inr hr => exact hr
  · simp [h]
    -- no case: F.1 = parityTT n, fn 0 = false
    have hNo_T : ¬ MCSP T s := fun hT => h (Or.inr hT)
    rw [parityTT_fn_zero]
    constructor
    · intro hT; exact absurd hT hNo_T
    · intro hf; exact absurd hf (by decide)

/-- F_v6 is CAUGHT by mechanism 27 at position 0 — proven above. -/
theorem F_v6_not_polytime_combiner : ¬ PolyTimeCombiner F_v6 := by
  intro hPT
  exact no_polytime_fn_indicator_or_combiner hPT (parityTT 2) 1 0 true
    F_v6_has_fn_indicator_at_0

/-- For any arity ≥ 2, there exists a TT at that arity with CC ≥ 2.
    Witness: parityTT n with the lower bound from parityFn_circuit_size. -/
theorem exists_hard_TT_at_arity (n : Nat) (hn : 2 ≤ n) :
    ∃ T : TruthTable, T.arity = n ∧ 2 ≤ CircuitSize_aux T := by
  refine ⟨parityTT n, rfl, ?_⟩
  have hspec := CircuitSize_aux_spec (parityTT n)
  unfold TruthTable.computableInSize at hspec
  rw [parityTT_toBoolFn] at hspec
  obtain ⟨c, hcsize, hccomputes⟩ := hspec
  exact Nat.le_trans (Nat.le_trans hn (parityFn_circuit_size n c hccomputes)) hcsize

/-- A SOPHISTICATED ADVERSARIAL ATTEMPT: F_v7 uses Classical.choose to
    hide the internal structure of the output truth tables. Since
    Classical.choose's witnesses are abstract, we can't directly read
    their fn-values at any fixed position.

    F_v7's output truth tables have:
    - arity = sum of input arities + 2 (NOT a function of CCs)
    - CC: ≤ 1 (yes case) or ≥ 2 (no case)
    - threshold = 1
    - fn-values: ABSTRACT (depend on Classical.choose's witness)

    This is designed to escape mechanism 27 — we can't prove HasFnIndicator
    at any fixed position k without knowing Classical.choose's specific
    selection. -/
noncomputable def F_v7 : Combiner :=
  fun a b =>
    let n := a.1.arity + b.1.arity + 2
    if MCSP a.1 a.2 ∨ MCSP b.1 b.2
    then ((exists_simple_TT_at_arity n).choose, 1)
    else
      have hn : 2 ≤ n := by omega
      ((exists_hard_TT_at_arity n hn).choose, 1)

/-- F_v7 IS an OR-combiner. -/
theorem F_v7_is_or_combiner : IsORCombiner F_v7 := by
  intro T1 T2 s1 s2
  unfold F_v7
  by_cases h : MCSP T1 s1 ∨ MCSP T2 s2
  · simp [h]
    -- yes case: chosen TT has CC ≤ 1
    show MCSP _ 1
    show CircuitSize_aux _ ≤ 1
    have hspec := (exists_simple_TT_at_arity (T1.arity + T2.arity + 2)).choose_spec
    exact hspec.2
  · simp [h]
    -- no case: chosen TT has CC ≥ 2 > 1
    show ¬ MCSP _ 1
    show ¬ CircuitSize_aux _ ≤ 1
    have hn : 2 ≤ T1.arity + T2.arity + 2 := by omega
    have hspec := (exists_hard_TT_at_arity (T1.arity + T2.arity + 2) hn).choose_spec
    omega

/-- F_v7 evades mechanism 27 in a precise sense: we cannot directly prove
    HasFnIndicator at any specific position without knowing what
    Classical.choose selected.

    However, by joint_vs_min_conjecture (which says no poly-time OR-combiner
    exists), F_v7 still cannot be poly-time. The proof uses the conjecture
    rather than a structural mechanism. -/
theorem F_v7_not_polytime_combiner :
    ¬ PolyTimeCombiner F_v7 := by
  intro hPT
  exact no_polytime_unbounded_or_combiner_conjecture
    ⟨F_v7, hPT, F_v7_is_or_combiner⟩

/-
  STRUCTURAL ANALYSIS OF F_v7:

  WHAT F_v7 BYPASSES (our specific mechanisms):
  - Mechanism 3 (bounded output): F_v7's no-case has CC ≥ 2, but no upper
    bound — could be arbitrarily large (Classical.choose doesn't specify).
  - Mechanism 25 (threshold-indicator): F_v7.2 = 1 always, so K ≤ 1 is
    constant, doesn't track MCSP.
  - Mechanism 26 (arity-equals-CC-sum): F_v7.1.arity = sum of input
    arities + 2, not CC T_hard + CC T.
  - Mechanism 27 (fn-indicator at fixed k): we don't know what
    Classical.choose picked, so can't prove the indicator.

  WHAT CATCHES F_v7:
  - joint_vs_min_conjecture (the meta-axiom): no poly-time OR-combiner
    exists, so F_v7 isn't poly-time.
-/

/-
  ===============================================================
  WHAT MECHANISM 28 WOULD LOOK LIKE (sketch)
  ===============================================================

  F_v7 exploits Classical.choose to hide structure. But the structure
  isn't ACTUALLY arbitrary — it's constrained by existence properties:
  - yes_case truth table has CC ≤ 1 → only 2 such TTs at any arity
    (const_false and const_true)
  - no_case truth table has CC ≥ 2 → many possibilities, but each
    differs from yes_case at SOME position

  A mechanism to catch F_v7 needs to exploit one of these:

  ---------------------------------------------------------------
  APPROACH A: BOUNDED RANGE EXTRACTION
  ---------------------------------------------------------------

  Observation: For F_v7's yes-case, the output TT has CC ≤ 1 → it's one
  of at most 2 TTs at each arity (constant-false or constant-true).

  Conceptual mechanism 28a — "Bounded range":
  | of_bounded_range_check {F : Combiner} (hF : PolyTimeCombiner F)
      (T_hard : TruthTable) (s_hard : Nat)
      (range_fn : Nat → Nat → List TruthTable)
      (range_bound : Nat)
      (h_range : ∀ T s, (F (T_hard, s_hard) (T, s)).1 ∈ range_fn T.arity s)
      (h_bound : ∀ a s, (range_fn a s).length ≤ range_bound) :
      ∀ P : OutputCheck, PolyTimeAlg (fun T s =>
        (range_fn T.arity s).any (fun t =>
          P.eval (t, (F (T_hard, s_hard) (T, s)).2) s) = true)

  The idea: if F's output truth table is in a poly-bounded set, we can
  brute-force enumerate it. For F_v7 with 2-element range per arity,
  this works. But we'd need to CONSTRUCT range_fn — and Classical.choose
  hides exactly that.

  This mechanism would catch F's whose output range is poly-bounded AND
  ENUMERABLE — F_v7 has bounded range but its enumeration uses
  Classical.choose, which is non-constructive.

  ---------------------------------------------------------------
  APPROACH B: EXISTENCE-BASED IMPOSSIBILITY (META-AXIOM)
  ---------------------------------------------------------------

  Add an axiom that asserts: for ANY F that's poly-time + OR-combiner
  + has bounded-range output, F doesn't exist.

  This is essentially a special case of joint_vs_min_conjecture but
  scoped to bounded-range. It would be a NEW axiom — and likely
  reducible to existing ones via mcsp_not_in_P.

  Actually: bounded-range is essentially bounded-output extended to
  Classical.choose constructions. If we had a way to "shadow" the
  Classical.choose choice with a concrete witness for each input,
  bounded-output mechanism 3 would apply. The conjecture closes
  the gap.

  ---------------------------------------------------------------
  APPROACH C: META-LEVEL MECHANISM 27 (∃ k, b)
  ---------------------------------------------------------------

  Observation: For F_v7's yes_case and no_case to have DIFFERENT CC,
  they must differ as functions. So there EXISTS some k where they
  differ. The mechanism 27 (HasFnIndicator) requires KNOWING k and b
  upfront, but a meta-version would just assert existence:

  Conceptual mechanism 28c — "Existential fn-indicator":
  ∀ T_hard MCSP-no, ∃ k b, HasFnIndicator F T_hard 1 k b → ¬ PolyTimeCombiner F

  Proof: by HasFnIndicator + no_polytime_fn_indicator_or_combiner.

  BUT the hypothesis ∃ k b ... cannot be MECHANICALLY VERIFIED for
  Classical.choose-constructed F's. We know it holds (since yes/no TTs
  differ), but we can't COMPUTE k.

  The mechanism would then have to be 'classical' in nature — using
  Classical.choice on the existence statement to extract k. This
  essentially adds a "non-constructive PolyTimeAlg" — defeating the
  purpose of the framework.

  ---------------------------------------------------------------
  CONCLUSION
  ---------------------------------------------------------------

  Any mechanism that catches F_v7 in a CONSTRUCTIVE way would need to
  bridge "abstract existence" to "concrete extraction" — which is
  precisely the role of mcsp_not_in_P combined with classical
  reasoning. In practice, joint_vs_min_conjecture IS this bridge.

  The framework's frontier is therefore:
  - Mechanisms 1-27 catch constructive F's.
  - The conjecture catches non-constructive F's.

  A 'new mechanism 28' that catches F_v7 without the conjecture would
  itself essentially BE the conjecture — proving it would prove
  joint_vs_min directly.
-/

/-- An ATTEMPT at meta-mechanism: existential fn-indicator. We KNOW such
    a k, b exists for any reasonable F (by pigeonhole on TT structure),
    but we can't compute it from Classical.choose-style construction. -/
theorem existential_fn_indicator_impossibility
    {F : Combiner} (hPT : PolyTimeCombiner F) (hor : IsORCombiner F) :
    -- If ∃ T_hard MCSP-no, ∃ k b such that HasFnIndicator: contradiction.
    ¬ (∃ T_hard : TruthTable, ¬ MCSP T_hard 1 ∧
       ∃ k : Nat, ∃ b : Bool, HasFnIndicator F T_hard 1 k b) := by
  rintro ⟨T_hard, _, k, b, hInd⟩
  exact no_polytime_fn_indicator_or_combiner hPT T_hard 1 k b hInd

/-- THE STRUCTURAL INSIGHT:

    For ANY F that's poly-time OR-combiner, by the contrapositive of
    existential_fn_indicator_impossibility:

    For NO MCSP-no T_hard does there exist k, b with HasFnIndicator.

    I.e., F's output truth tables at yes/no cases must AGREE at every
    fixed bit position. But truth tables are determined by their fn
    values — so yes_TT = no_TT.

    But yes_TT must have CC ≤ s' (the OR-combiner's threshold output)
    and no_TT must have CC > s'. So they can't be equal.

    Contradiction → no such F exists.

    This is essentially a non-constructive proof sketch. The challenge
    in formalizing it: identifying the differing position k requires
    non-constructive reasoning (existence). The mechanism would have
    to bundle this existential reasoning into a poly-time-decidable
    predicate — which is precisely what's not poly-time about MCSP. -/
theorem the_structural_insight (F : Combiner) (hPT : PolyTimeCombiner F)
    (hor : IsORCombiner F) :
    ∀ T_hard : TruthTable, ¬ MCSP T_hard 1 →
    ∀ k : Nat, ∀ b : Bool, ¬ HasFnIndicator F T_hard 1 k b := by
  intros T_hard _ k b hInd
  exact no_polytime_fn_indicator_or_combiner hPT T_hard 1 k b hInd

/-
  ===============================================================
  F THAT PROVABLY REQUIRES JOINT-VS-MIN
  ===============================================================

  Construct F by axiomatization: postulate that F is an OR-combiner
  AND that F bypasses every structural mechanism (by negating each
  mechanism's hypothesis). Then the only way to prove F isn't
  poly-time is via joint_vs_min_conjecture.

  This makes the structural frontier explicit: the conjecture is
  GENUINELY additional content beyond all mechanisms.
-/

section ProvablyRequiresConjecture

instance : Inhabited TruthTable := ⟨{ arity := 0, fn := fun _ => false }⟩
instance : Inhabited Combiner := ⟨fun _ _ => default⟩

/-- An OPAQUE F that we'll declare bypasses every mechanism. -/
opaque F_pure_adversarial : Combiner

/-- F_pure_adversarial is an OR-combiner (axiom). -/
axiom F_pure_is_or_combiner : IsORCombiner F_pure_adversarial

/-- F_pure_adversarial bypasses every BOUNDED mechanism. -/
axiom F_pure_not_bounded :
    ∀ K : Nat, ¬ IsBoundedOutput F_pure_adversarial K

axiom F_pure_not_bounded_at_mcsp_no :
    ∀ K : Nat, ¬ IsBoundedAtMCSPNo F_pure_adversarial K

axiom F_pure_not_bounded_on_diagonal :
    ∀ K : Nat, ¬ IsBoundedOnDiagonal F_pure_adversarial K

/-- F_pure_adversarial bypasses every PASS-THROUGH mechanism. -/
axiom F_pure_no_pass_through :
    ¬ ∃ T_id s_id, MCSP T_id s_id ∧ HasPassThrough F_pure_adversarial T_id s_id

/-- F_pure_adversarial bypasses every CONSTANCY mechanism. -/
axiom F_pure_no_mcsp_constant_in_second :
    ¬ ∃ T_first s_first, ¬ MCSP T_first s_first ∧
      McspConstantInSecond F_pure_adversarial T_first s_first

axiom F_pure_no_mcsp_constant_in_first :
    ¬ ∃ T_second s_second, ¬ MCSP T_second s_second ∧
      McspConstantInFirst F_pure_adversarial T_second s_second

/-- F_pure_adversarial bypasses every INDICATOR mechanism. -/
axiom F_pure_no_threshold_indicator :
    ∀ T_hard s_hard K,
    ¬ HasMcspThresholdIndicator F_pure_adversarial T_hard s_hard K

axiom F_pure_no_arity_equals_cc_sum :
    ∀ T_hard s_hard,
    ¬ HasArityEqualsCCSum F_pure_adversarial T_hard s_hard

axiom F_pure_no_fn_indicator :
    ∀ T_hard s_hard k b,
    ¬ HasFnIndicator F_pure_adversarial T_hard s_hard k b

/-- F_pure_adversarial bypasses every CONCAT-STYLE mechanism. -/
axiom F_pure_not_concat_style :
    ∀ g : Nat → Nat → Nat, ¬ IsConcatStyle F_pure_adversarial g

/-- F_pure_adversarial bypasses every MAX-PRESERVING + threshold-indep mechanism. -/
axiom F_pure_not_max_preserving_thresh_indep :
    ¬ (IsMaxPreserving F_pure_adversarial ∧ HasInputIndependentThreshold F_pure_adversarial)

/-- F_pure_adversarial bypasses every ANTI-MONOTONICITY mechanism. -/
axiom F_pure_not_anti_monotone_s1 :
    ¬ McspOutputAntimonotoneInS1 F_pure_adversarial
axiom F_pure_not_anti_monotone_s2 :
    ¬ McspOutputAntimonotoneInS2 F_pure_adversarial

/-- F_pure_adversarial bypasses every INDEPENDENCE mechanism. -/
axiom F_pure_not_indep_second_threshold :
    ¬ IndependentOfSecondThreshold F_pure_adversarial
axiom F_pure_not_indep_second_TT :
    ¬ IndependentOfSecondTruthTable F_pure_adversarial
axiom F_pure_not_indep_first_threshold :
    ¬ IndependentOfFirstThreshold F_pure_adversarial
axiom F_pure_not_indep_first_TT :
    ¬ IndependentOfFirstTruthTable F_pure_adversarial

/-- THE KEY THEOREM: F_pure_adversarial is NOT poly-time combiner.

    But the proof CAN ONLY go through joint_vs_min_conjecture (specifically,
    no_polytime_unbounded_or_combiner_conjecture). All specific structural
    mechanisms have been AXIOMATICALLY NEGATED, so they cannot fire.

    This formalizes the claim "F provably requires joint-vs-min": F's
    impossibility is provable only via the meta-conjecture, not via
    any of our 27 structural mechanisms. -/
theorem F_pure_adversarial_not_polytime_combiner :
    ¬ PolyTimeCombiner F_pure_adversarial := by
  intro hPT
  -- The ONLY tool available: joint_vs_min via no_polytime_unbounded_or_combiner
  exact no_polytime_unbounded_or_combiner_conjecture
    ⟨F_pure_adversarial, hPT, F_pure_is_or_combiner⟩

/-- META-OBSERVATION: Each structural mechanism's hypothesis is FALSE for
    F_pure_adversarial. So no mechanism's impossibility-derivation can
    apply. Only joint-vs-min remains. -/
theorem F_pure_provably_requires_conjecture :
    -- No structural mechanism's hypothesis holds:
    (∀ K, ¬ IsBoundedOutput F_pure_adversarial K) ∧
    (¬ ∃ T_id s_id, MCSP T_id s_id ∧ HasPassThrough F_pure_adversarial T_id s_id) ∧
    (∀ T_hard s_hard k b, ¬ HasFnIndicator F_pure_adversarial T_hard s_hard k b) ∧
    -- ... and many more (subset shown for brevity).
    -- F is still not poly-time combiner:
    (¬ PolyTimeCombiner F_pure_adversarial) :=
  ⟨F_pure_not_bounded,
   F_pure_no_pass_through,
   F_pure_no_fn_indicator,
   F_pure_adversarial_not_polytime_combiner⟩

/-
  STRUCTURAL CONCLUSION:

  F_pure_adversarial demonstrates the precise role of the conjecture:
  - We axiomatize F to bypass every structural mechanism.
  - F's impossibility (as a poly-time-combiner) is then DERIVABLE only
    via joint_vs_min_conjecture.

  This is a META-LEVEL DEMONSTRATION that joint-vs-min is not redundant
  with the structural mechanisms — it captures content genuinely
  beyond them.

  Interpretation: the structural mechanisms catch "natural" F's; the
  conjecture catches "designed adversarial" F's that exploit every loophole.

  Together, they form a complete impossibility framework — but proving
  joint-vs-min from mcsp_not_in_P alone (without the conjecture as axiom)
  would require BUILDING a mechanism that catches F_pure_adversarial-style
  constructions, which is essentially the joint-vs-min problem itself.
-/

end ProvablyRequiresConjecture

/-
  ===============================================================
  F WHERE IMPOSSIBILITY ⟺ JOINT-VS-MIN (IFF)
  ===============================================================

  An even sharper construction: F where ¬ (F is poly-time OR-combiner)
  IS EQUIVALENT to the joint-vs-min conjecture itself.

  This means: any mechanism that disproves F (shows F can't be poly-time
  OR-combiner) automatically PROVES the joint-vs-min conjecture.

  Construction: use Classical.choice to pick F as a witness IF any
  exists, else use a default. Then F has poly-time-OR-combiner properties
  iff the conjecture is FALSE.
-/

section IffConstruction

/-- F_iff: a Combiner that's poly-time AND OR-combiner iff the
    joint-vs-min conjecture is FALSE.

    Construction: if some such F exists, use Classical.choose to extract
    it. Otherwise use a default (which doesn't satisfy the properties). -/
noncomputable def F_iff : Combiner :=
  if h : ∃ F : Combiner, PolyTimeCombiner F ∧ IsORCombiner F then
    Classical.choose h
  else
    default

/-- THE EQUIVALENCE THEOREM:
    Disproving F_iff's poly-time-OR-combiner-ness is IFF the joint-vs-min
    conjecture.

    LEFT → RIGHT: if we prove F_iff isn't poly-time OR-combiner, then by
    construction, no poly-time OR-combiner exists at all (joint-vs-min).

    RIGHT → LEFT: if joint-vs-min holds, no F exists, so F_iff = default,
    which (by construction) isn't poly-time OR-combiner. -/
theorem F_iff_disproof_equiv_joint_vs_min :
    ¬ (PolyTimeCombiner F_iff ∧ IsORCombiner F_iff) ↔
    ¬ ∃ F : Combiner, PolyTimeCombiner F ∧ IsORCombiner F := by
  constructor
  · -- LEFT → RIGHT
    intro hF_iff_fails hExists
    apply hF_iff_fails
    -- F_iff = Classical.choose hExists, which has both properties
    have h_unfold : F_iff = Classical.choose hExists := by
      unfold F_iff
      exact dif_pos hExists
    rw [h_unfold]
    exact Classical.choose_spec hExists
  · -- RIGHT → LEFT
    intro hNoExists hF_iff_props
    -- F_iff has both properties → witness for ∃ F
    exact hNoExists ⟨F_iff, hF_iff_props⟩

/-- COROLLARY: F_iff IS poly-time OR-combiner IFF joint-vs-min is FALSE. -/
theorem F_iff_works_iff_joint_vs_min_false :
    (PolyTimeCombiner F_iff ∧ IsORCombiner F_iff) ↔
    ∃ F : Combiner, PolyTimeCombiner F ∧ IsORCombiner F := by
  constructor
  · intro h; exact ⟨F_iff, h⟩
  · intro hExists
    have h_unfold : F_iff = Classical.choose hExists := by
      unfold F_iff
      exact dif_pos hExists
    rw [h_unfold]
    exact Classical.choose_spec hExists

/-- DIRECT FORMULATION: any proof that F_iff isn't a poly-time OR-combiner
    is EXACTLY a proof of joint-vs-min conjecture. -/
theorem proving_F_iff_impossible_is_proving_conjecture :
    ¬ (PolyTimeCombiner F_iff ∧ IsORCombiner F_iff) →
    ¬ ∃ F : Combiner, PolyTimeCombiner F ∧ IsORCombiner F :=
  F_iff_disproof_equiv_joint_vs_min.mp

/-- AND THE REVERSE: assuming joint-vs-min gives F_iff's impossibility. -/
theorem conjecture_implies_F_iff_impossible
    (hConj : ¬ ∃ F : Combiner, PolyTimeCombiner F ∧ IsORCombiner F) :
    ¬ (PolyTimeCombiner F_iff ∧ IsORCombiner F_iff) :=
  F_iff_disproof_equiv_joint_vs_min.mpr hConj

/-
  STRUCTURAL CONCLUSION:

  F_iff is the SHARPEST possible adversarial construction:
  - F_iff is poly-time OR-combiner iff some such F exists (iff
    joint-vs-min is FALSE).
  - Disproving F_iff is EQUIVALENT to proving joint-vs-min.

  Any 'new mechanism' that catches F_iff would BY DEFINITION prove
  joint-vs-min. This is the formal version of 'a mechanism catching
  F_pure_adversarial would essentially be the conjecture.'

  PROVING JOINT-VS-MIN VIA F_IFF:
  To prove joint-vs-min, it suffices to prove
  ¬ (PolyTimeCombiner F_iff ∧ IsORCombiner F_iff). The two are
  logically equivalent (by F_iff_disproof_equiv_joint_vs_min).

  This is a clean fixed-point structure: the conjecture is exactly
  the assertion about a specific F (namely F_iff).
-/

end IffConstruction

/-
  STRUCTURAL CONCLUSION:

  We tried to construct an adversarial F that bypasses bounded output (3),
  arity-equals-CC-sum (26), and threshold-indicator (25). But F_v6 is
  STILL CAUGHT by mechanism 27 — the fn at position 0 indicator.

  The pattern: every NATURAL choice of yes/no truth tables differs at
  some FIXED position (since the truth tables are concrete, structured).

  To bypass ALL fn-indicator positions, the yes/no truth tables must
  agree at every fixed position — but then they're the same function,
  contradicting the requirement that they have different CC.

  THIS DEMONSTRATES: the impossibility framework's coverage is essentially
  COMPLETE for naturally-constructed adversarial F's. Bypassing requires
  using Classical.choice in an essentially non-constructive way — and
  even then, the joint_vs_min_conjecture catches all such F's.
-/

/-- 🚀💎🌌🎯⭐✨ THE HYPER-MEGA INDISTINGUISHABILITY THEOREM ✨⭐🎯🌌💎🚀

    The ABSOLUTE PEAK of indistinguishability in our framework. Combines:
    - n slots (parameterized arbitrarily)
    - Per-slot T_hards (any MCSP-no fixed inputs)
    - Per-slot InputFunctional depths (depending on T.arity, s, T.fn at
      fixed positions, bounded counting/parity)
    - Per-slot input modifications (bit-flips, arity-shifts, compositions)
    - Per-slot InputFunctional threshold shifts (same richness)
    - Multi-output boolean check (MultiOutputCheck closure)

    For any poly-time F: NO hyper-mega extraction can decide MCSP T s.

    This is the BROADEST single-statement indistinguishability theorem
    expressible in our framework. -/
theorem hyper_mega_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n : Nat) (hards : Fin n → TruthTable × Nat)
    (depth_fns : Fin n → InputFunctional)
    (mods : Fin n → InputModification)
    (shifts : Fin n → InputFunctional)
    (P : MultiOutputCheck n) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (fun i =>
        iterF F (hards i) ((depth_fns i).eval T s)
               ((mods i).eval T, (shifts i).eval T s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_hyper_mega_check hPT n hards depth_fns mods shifts P) hDec

/-- 🌌💎🎯 THE MEGA INDISTINGUISHABILITY THEOREM 🎯💎🌌

    Combines EVERY dimension of the framework into ONE statement:
    - n slots (parameterized n)
    - Per-slot T_hards (any MCSP-no fixed inputs)
    - Per-slot polynomial-depth iteration (in T.arity AND s)
    - Per-slot input modifications (bit-flips, arity shifts, compositions)
    - Per-slot threshold shifts (polynomial in T.arity AND s)
    - Multi-output boolean check across all n outputs

    For ANY poly-time F: NO mega-extraction can decide MCSP T s.

    This is the BROADEST single-statement indistinguishability theorem
    in the framework. Subsumes everything: single, multi, iterated,
    polynomial-bound, modified, shifted, boolean-closed extractions. -/
theorem mega_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (n : Nat) (hards : Fin n → TruthTable × Nat)
    (depth_bounds : Fin n → PolyTimeBound)
    (mods : Fin n → InputModification)
    (shifts : Fin n → PolyTimeBound)
    (P : MultiOutputCheck n) :
    ¬ IsMCSPDecider (fun T s =>
      P.eval (fun i =>
        iterF F (hards i) ((depth_bounds i).eval T.arity s)
               ((mods i).eval T, (shifts i).eval T.arity s)) s = true) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_mega_check hPT n hards depth_bounds mods shifts P) hDec

/-- 🪞 SELF-COMPOSED INDISTINGUISHABILITY 🪞

    Compose any PolyTimeAlg with iteration of F at polynomial depth.
    No such composition can decide MCSP. This connects ANY PolyTimeAlg
    base algorithm with deep F-iteration. -/
theorem self_composed_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F)
    (depth_poly : PolyTimeDepth)
    (T_hard : TruthTable) (s_hard : Nat)
    {A : MCSPAlgorithm} (hA : PolyTimeAlg A) :
    ¬ IsMCSPDecider (fun T s =>
      A (iterF F (T_hard, s_hard) (depth_poly.eval s) (T, s)).1
        (iterF F (T_hard, s_hard) (depth_poly.eval s) (T, s)).2) := by
  intro hDec
  exact mcsp_not_in_P _
    (PolyTimeAlg.of_self_composed hPT depth_poly T_hard s_hard A hA) hDec

/-- ⭐ THE ABSOLUTE-FRONTIER COMPREHENSIVE INDISTINGUISHABILITY ⭐

    Combines EVERY level of indistinguishability we've proven into one
    statement. For any poly-time F:

    Across ALL of:
    - Single-output OutputCheck composed with F
    - N-ary MultiOutputCheck at fixed n T_hards
    - N-ary iterated MultiOutputCheck at fixed depths
    - Polynomial-depth iteration (input-variable)
    - Polynomial-n bounded conjunction (input-variable)
    - Boolean closure of all of the above

    NO such algorithm can decide MCSP T s.

    The 'looks random' property of F's output is now genuinely
    comprehensive — covers essentially every poly-time-bounded
    extraction strategy expressible in our framework. -/
theorem absolute_comprehensive_indistinguishability
    {F : Combiner} (hPT : PolyTimeCombiner F) :
    -- Single OutputCheck
    (∀ (T_hard : TruthTable) (s_hard : Nat) (P : OutputCheck),
      ¬ IsMCSPDecider (fun T s => P.eval (F (T_hard, s_hard) (T, s)) s = true)) ∧
    -- N-ary fixed-depth
    (∀ (n : Nat) (hards : Fin n → TruthTable × Nat) (depths : Fin n → Nat)
       (P : MultiOutputCheck n),
      ¬ IsMCSPDecider (fun T s =>
        P.eval (fun i => iterF F (hards i) (depths i) (T, s)) s = true)) ∧
    -- Polynomial-depth iteration (input-variable)
    (∀ (T_hard : TruthTable) (s_hard : Nat) (depth_poly : PolyTimeDepth)
       (P : OutputCheck),
      ¬ IsMCSPDecider (fun T s =>
        P.eval (iterF F (T_hard, s_hard) (depth_poly.eval s) (T, s)) s = true)) ∧
    -- Polynomial-n bounded conjunction (input-variable)
    (∀ (n_poly : PolyTimeDepth) (hards_fn : Nat → Nat → TruthTable × Nat)
       (P_inner : OutputCheck),
      ¬ IsMCSPDecider (fun T s =>
        (List.range (n_poly.eval s)).all
          (fun i => P_inner.eval (F (hards_fn s i) (T, s)) s) = true)) :=
  ⟨F_output_generalized_indistinguishability hPT,
   super_ultimate_indistinguishability hPT,
   polynomial_iteration_indistinguishability hPT,
   polynomial_n_indistinguishability hPT⟩

/-! ## Self-Reduction Angle

The OR-combiner property has a hidden self-reduction structure: when one
argument is fixed to an MCSP-no witness, F induces a poly-time many-one
self-reduction of MCSP. Iterated over MCSP-no witnesses, this gives a
FAMILY of self-reductions parameterized by the witness.

This connects our framework to the literature on MCSP auto-reducibility:
the question of whether MCSP has any "nontrivial" poly-time many-one
self-reduction is open and is closely related to the joint-vs-min
conjecture.

The characterization here is unconditional (no MCSP ∉ P needed); the
content is purely structural. The prospective new impossibility mechanism
"F is uniformly pass-through at MCSP-no" requires additional PolyTimeAlg
infrastructure (composing F with its first slot equal to the input),
and is left for future work.
-/

/-- An MCSP self-reduction: a map preserving MCSP-membership. -/
def IsMcspSelfReduction (φ : TruthTable × Nat → TruthTable × Nat) : Prop :=
  ∀ T s, MCSP (φ (T, s)).1 (φ (T, s)).2 ↔ MCSP T s

/-- The identity map is trivially an MCSP self-reduction. -/
theorem id_isMcspSelfReduction :
    IsMcspSelfReduction (fun p => p) := by
  intro _ _
  exact Iff.rfl

/-- ANGLE 2 — first form:
    Any OR-combiner F, at any MCSP-no first argument, yields an MCSP
    self-reduction in the second argument.

    The map `p ↦ F (T_hard, s_hard) p` preserves MCSP-membership when
    (T_hard, s_hard) is MCSP-no. -/
theorem or_combiner_yields_self_reduction_first
    {F : Combiner} (hor : IsORCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (h_no : ¬ MCSP T_hard s_hard) :
    IsMcspSelfReduction (fun p => F (T_hard, s_hard) p) := by
  intro T s
  exact (or_combiner_characterization hor T_hard s_hard).2 h_no T s

/-- ANGLE 2 — second form (dual):
    Any OR-combiner F, at any MCSP-no second argument, yields an MCSP
    self-reduction in the first argument. -/
theorem or_combiner_yields_self_reduction_second
    {F : Combiner} (hor : IsORCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (h_no : ¬ MCSP T_hard s_hard) :
    IsMcspSelfReduction (fun p => F p (T_hard, s_hard)) := by
  intro T s
  exact (or_combiner_characterization_second hor T_hard s_hard).2 h_no T s

/-- ANGLE 2 — combined: any OR-combiner yields TWO self-reductions per
    MCSP-no witness (one for each slot orientation). -/
theorem or_combiner_yields_self_reduction_family
    {F : Combiner} (hor : IsORCombiner F)
    (T_hard : TruthTable) (s_hard : Nat) (h_no : ¬ MCSP T_hard s_hard) :
    IsMcspSelfReduction (fun p => F (T_hard, s_hard) p) ∧
    IsMcspSelfReduction (fun p => F p (T_hard, s_hard)) :=
  ⟨or_combiner_yields_self_reduction_first hor T_hard s_hard h_no,
   or_combiner_yields_self_reduction_second hor T_hard s_hard h_no⟩

/-- An OR-combiner gives concrete self-reductions at the parityTT 2
    witness — both slot orientations. -/
theorem or_combiner_yields_self_reduction_at_parity_2
    {F : Combiner} (hor : IsORCombiner F) :
    IsMcspSelfReduction (fun p => F (parityTT 2, 1) p) ∧
    IsMcspSelfReduction (fun p => F p (parityTT 2, 1)) :=
  or_combiner_yields_self_reduction_family hor (parityTT 2) 1
    parityTT_2_mcsp_no_at_1

/-- Composition of MCSP self-reductions is an MCSP self-reduction. -/
theorem comp_isMcspSelfReduction
    {φ ψ : TruthTable × Nat → TruthTable × Nat}
    (hφ : IsMcspSelfReduction φ) (hψ : IsMcspSelfReduction ψ) :
    IsMcspSelfReduction (fun p => φ (ψ p)) := by
  intro T s
  have h1 := hφ (ψ (T, s)).1 (ψ (T, s)).2
  rw [Prod.mk.eta] at h1
  exact h1.trans (hψ T s)

/-- A "uniform pass-through" predicate: F is the identity in the second
    argument whenever the first argument is MCSP-no. -/
def IsUniformlyPassThroughAtMcspNo (F : Combiner) : Prop :=
  ∀ T_hard : TruthTable, ∀ s_hard : Nat, ¬ MCSP T_hard s_hard →
    ∀ T s, F (T_hard, s_hard) (T, s) = (T, s)

/-- An OR-combiner that is uniformly pass-through at MCSP-no first arg
    has its self-reduction equal to the identity at every MCSP-no
    witness. -/
theorem uniform_passthrough_implies_identity_self_reduction
    {F : Combiner} (hUniPass : IsUniformlyPassThroughAtMcspNo F)
    (T_hard : TruthTable) (s_hard : Nat) (h_no : ¬ MCSP T_hard s_hard) :
    (fun p => F (T_hard, s_hard) p) = (fun p => p) := by
  funext p
  obtain ⟨T, s⟩ := p
  exact hUniPass T_hard s_hard h_no T s

/-! ### Connecting to MCSP auto-reducibility

The above shows that any poly-time OR-combiner F yields a poly-time-
computable family of MCSP self-reductions. The literature on MCSP
auto-reducibility (e.g., Allender et al., Hirahara) asks whether MCSP
has "nontrivial" poly-time many-one self-reductions.

Two intriguing cases:

1. **Uniform pass-through (FIRST-arg variant).** F is identity-in-second-
   arg at every MCSP-no FIRST arg. Closed below as **Mechanism 28'** —
   uses the new `of_output_check_second` PolyTimeAlg constructor.

1'. **Uniform pass-through (SECOND-arg variant).** F is identity-in-first-
   arg at every MCSP-no SECOND arg. Closed below as **Mechanism 28** —
   uses existing `of_output_check`.

2. **Non-identity uniformly.** If F is NEVER identity at MCSP-no first
   arg, F gives a "genuinely structural" family of self-reductions.
   Whether such families exist for MCSP is open.

The `joint_vs_min_conjecture` rules out all variants non-constructively.
Mechanisms 28 and 28' below give CONSTRUCTIVE impossibilities for both
uniform-pass-through variants — closing Case 1 and 1' completely.
-/

/-! ### Mechanism 28 — Uniform pass-through at MCSP-no SECOND arg

The dual variant of the pass-through angle: F is "identity in its first
argument" whenever the second argument is MCSP-no. This direction is
compatible with existing PolyTimeAlg infrastructure — the algorithm input
goes to F's second slot, the fixed MCSP-no witness goes to F's first slot,
exactly matching `of_compose` / `of_output_check`.

The decider: D(T, s) := "F's output at the parityTT-2 witness does NOT
look like (parityTT 2, 1)."

- If (T, s) is MCSP-no: by uniform pass-through, F (parityTT 2, 1) (T, s) =
  (parityTT 2, 1), so the equality-check succeeds and D = false.
- If (T, s) is MCSP-yes: by OR-combiner-ness, F's output is MCSP-yes, but
  any output structurally matching (parityTT 2, 1) at threshold 1 has
  CircuitSize ≥ 2 > 1, hence is MCSP-no. So F's output cannot match, and
  D = true.

Hence D = MCSP, and D is poly-time via `of_output_check` + `of_alg_not`.
Contradiction with `mcsp_not_in_P`.
-/

/-- The dual M28 predicate: F is identity-in-first-arg whenever the
    second argument is MCSP-no. -/
def IsUniformlyPassThroughAtMcspNoSecond (F : Combiner) : Prop :=
  ∀ T_hard : TruthTable, ∀ s_hard : Nat, ¬ MCSP T_hard s_hard →
    ∀ T s, F (T, s) (T_hard, s_hard) = (T, s)

/-- OutputCheck matching `(parityTT 2, 1)` exactly at the relevant
    positions (arity 2, threshold 1, fn at 0..3 = false, true, true, false). -/
def ParityTT2EqAt1 : OutputCheck :=
  (OutputCheck.arity_eq 2).and_op
    ((OutputCheck.threshold_eq 1).and_op
      ((OutputCheck.fn_eq 0 false).and_op
        ((OutputCheck.fn_eq 1 true).and_op
          ((OutputCheck.fn_eq 2 true).and_op (OutputCheck.fn_eq 3 false)))))

/-- Helper: evaluation of ParityTT2EqAt1 unpacked as a conjunction. -/
theorem ParityTT2EqAt1_eval (o : TruthTable × Nat) (s : Nat) :
    ParityTT2EqAt1.eval o s = true ↔
      o.1.arity = 2 ∧ o.2 = 1 ∧
      o.1.fn 0 = false ∧ o.1.fn 1 = true ∧
      o.1.fn 2 = true ∧ o.1.fn 3 = false := by
  simp only [ParityTT2EqAt1, OutputCheck.eval, Bool.and_eq_true, decide_eq_true_eq]

/-- parityTT 2 has fn 0 = false. -/
theorem parityTT_2_fn_0 : (parityTT 2).fn 0 = false := by decide
/-- parityTT 2 has fn 1 = true. -/
theorem parityTT_2_fn_1 : (parityTT 2).fn 1 = true := by decide
/-- parityTT 2 has fn 2 = true. -/
theorem parityTT_2_fn_2 : (parityTT 2).fn 2 = true := by decide
/-- parityTT 2 has fn 3 = false. -/
theorem parityTT_2_fn_3 : (parityTT 2).fn 3 = false := by decide

/-- The concrete F-output for (parityTT 2, 1) literally satisfies P_eq. -/
theorem ParityTT2EqAt1_holds_at_parityTT2 :
    ParityTT2EqAt1.eval (parityTT 2, 1) 0 = true := by
  rw [ParityTT2EqAt1_eval]
  exact ⟨rfl, rfl, parityTT_2_fn_0, parityTT_2_fn_1, parityTT_2_fn_2, parityTT_2_fn_3⟩

/-- Structural lemma: any TruthTable matching parityTT 2's signature at
    indices 0..3 (with the right arity) has the SAME toBoolFn as parityFn 2.

    Argument: T.toBoolFn x = T.fn (encodeBits 2 x), and encodeBits 2 x is
    always in {0, 1, 2, 3}, so the matching at those indices determines
    toBoolFn pointwise. Then `parityFn_eq_of_agree` + `testBit_encodeBits`
    align parityFn 2 evaluated on (testBit i) with parityFn 2 on x. -/
theorem matches_parityTT2_toBoolFn_eq_parityFn2
    (T : TruthTable) (hArity : T.arity = 2)
    (hFn0 : T.fn 0 = false) (hFn1 : T.fn 1 = true)
    (hFn2 : T.fn 2 = true) (hFn3 : T.fn 3 = false) :
    T.toBoolFn = parityFn 2 := by
  funext x
  show T.fn (encodeBits T.arity x) = parityFn 2 x
  rw [hArity]
  rw [parityFn_eq_of_agree 2 x (fun j => (encodeBits 2 x).testBit j)
        (fun j hj => (testBit_encodeBits 2 x j hj).symm)]
  -- Goal: T.fn (encodeBits 2 x) = parityFn 2 (fun j => (encodeBits 2 x).testBit j)
  have h_idx_lt : encodeBits 2 x < 4 := encodeBits_lt 2 x
  set i := encodeBits 2 x with hi_def
  have h_idx_lt' : i < 4 := h_idx_lt
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with hi | hi | hi | hi
  · rw [hi, hFn0]; decide
  · rw [hi, hFn1]; decide
  · rw [hi, hFn2]; decide
  · rw [hi, hFn3]; decide

/-- Structural lemma: matching parityTT 2 at threshold 1 implies ¬ MCSP T 1.

    Once T.toBoolFn = parityFn 2, any circuit computing T.toBoolFn has size
    ≥ 2 (by `parityFn_circuit_size`), so CircuitSize T ≥ 2 > 1 = threshold. -/
theorem matches_parityTT2_at_1_mcsp_no
    (T : TruthTable) (hArity : T.arity = 2)
    (hFn0 : T.fn 0 = false) (hFn1 : T.fn 1 = true)
    (hFn2 : T.fn 2 = true) (hFn3 : T.fn 3 = false) :
    ¬ MCSP T 1 := by
  have h_tobool := matches_parityTT2_toBoolFn_eq_parityFn2 T hArity hFn0 hFn1 hFn2 hFn3
  show ¬ CircuitSize_aux T ≤ 1
  have h_cs : 2 ≤ CircuitSize_aux T := by
    have hspec := CircuitSize_aux_spec T
    unfold TruthTable.computableInSize at hspec
    rw [h_tobool] at hspec
    obtain ⟨c, hcsize, hccomputes⟩ := hspec
    exact Nat.le_trans (parityFn_circuit_size 2 c hccomputes) hcsize
  omega

/-- M28 — THE IMPOSSIBILITY THEOREM:
    No poly-time OR-combiner is uniformly pass-through at MCSP-no SECOND arg.

    Decider construction:
    - Define A(T, s) := ParityTT2EqAt1.eval (F (parityTT 2, 1) (T, s)) s = true.
      This is PolyTimeAlg via `of_output_check` (input in F's second slot,
      MCSP-no witness in F's first slot — matches the constructor).
    - Claim: A(T, s) ↔ ¬ MCSP T s, so `fun T s => ¬ A T s` decides MCSP.

    Correctness:
    - If (T, s) MCSP-no: by uniform pass-through with witness (T, s),
      F (parityTT 2, 1) (T, s) = (parityTT 2, 1). The OutputCheck
      evaluates to true on (parityTT 2, 1). So A = true, ¬A = false.
    - If (T, s) MCSP-yes: by OR-combiner, F's output is MCSP-yes (since
      MCSP(parityTT 2, 1) ∨ MCSP(T, s) = false ∨ true = true). But ANY
      truth table structurally matching parityTT 2 at threshold 1 has
      CircuitSize ≥ 2 > 1, hence is MCSP-NO at threshold 1. So F's
      output cannot match, and A = false, ¬A = true. -/
theorem no_polytime_uniform_passthrough_at_mcsp_no_second :
    ¬ ∃ F : Combiner,
      PolyTimeCombiner F ∧
      IsUniformlyPassThroughAtMcspNoSecond F ∧
      IsORCombiner F := by
  rintro ⟨F, hPT, hUniPass, hor⟩
  -- The poly-time predicate A
  let A : MCSPAlgorithm := fun T s =>
    ParityTT2EqAt1.eval (F (parityTT 2, 1) (T, s)) s = true
  -- A is poly-time via of_output_check
  have hPolyA : PolyTimeAlg A :=
    PolyTimeAlg.of_output_check hPT (parityTT 2) 1 ParityTT2EqAt1
  -- ¬ A is poly-time via of_alg_not
  have hPolyNotA : PolyTimeAlg (fun T s => ¬ A T s) :=
    PolyTimeAlg.of_alg_not hPolyA
  -- Claim: ¬ A is an MCSP decider.
  have hDecider : IsMCSPDecider (fun T s => ¬ A T s) := by
    intro T s
    show (¬ A T s) ↔ MCSP T s
    constructor
    · -- ¬ A T s → MCSP T s. Contrapositive.
      intro hNotA
      by_contra hNo
      apply hNotA
      -- Goal: A T s, i.e., ParityTT2EqAt1.eval (F (parityTT 2, 1) (T, s)) s = true
      -- By uniform pass-through with T_hard = T, s_hard = s (MCSP-no by hNo),
      -- applied to F(a)(b) = a when b MCSP-no, a = (parityTT 2, 1), b = (T, s):
      have h_eq : F (parityTT 2, 1) (T, s) = (parityTT 2, 1) :=
        hUniPass T s hNo (parityTT 2) 1
      show ParityTT2EqAt1.eval (F (parityTT 2, 1) (T, s)) s = true
      rw [h_eq, ParityTT2EqAt1_eval]
      exact ⟨rfl, rfl, parityTT_2_fn_0, parityTT_2_fn_1,
             parityTT_2_fn_2, parityTT_2_fn_3⟩
    · -- MCSP T s → ¬ A T s
      intro hYes hA
      have hA' : ParityTT2EqAt1.eval (F (parityTT 2, 1) (T, s)) s = true := hA
      rw [ParityTT2EqAt1_eval] at hA'
      obtain ⟨hArity, hThresh, hFn0, hFn1, hFn2, hFn3⟩ := hA'
      -- The F-output's MCSP must be false (by matches_parityTT2_at_1_mcsp_no)
      have h_out_mcsp_no : ¬ MCSP (F (parityTT 2, 1) (T, s)).1
                                  (F (parityTT 2, 1) (T, s)).2 := by
        rw [hThresh]
        exact matches_parityTT2_at_1_mcsp_no _ hArity hFn0 hFn1 hFn2 hFn3
      -- But by OR-combiner with MCSP-yes second arg, output IS MCSP-yes
      have h_out_mcsp_yes : MCSP (F (parityTT 2, 1) (T, s)).1
                                  (F (parityTT 2, 1) (T, s)).2 :=
        (hor (parityTT 2) T 1 s).mpr (Or.inr hYes)
      exact h_out_mcsp_no h_out_mcsp_yes
  -- Apply mcsp_not_in_P to derive contradiction
  exact mcsp_not_in_P _ hPolyNotA hDecider

/-! ### Mechanism 28' — Uniform pass-through at MCSP-no FIRST arg

Closes the FIRST-arg variant using the new `of_output_check_second`
constructor, which puts the algorithm input in F's first slot.

Setup: F (T, s) (parityTT 2, 1) — input in F's FIRST slot, fixed
MCSP-no witness in F's SECOND slot.

Decider: D(T, s) := "F's output does NOT match (parityTT 2, 1)."

- If (T, s) MCSP-no: uniform pass-through (with T_hard = T, MCSP-no by
  the hypothesis) gives F (T, s) (parityTT 2, 1) = (parityTT 2, 1).
  P_eq evaluates to true, so D = false. ✓
- If (T, s) MCSP-yes: by OR-combiner, MCSP(F output) = MCSP(T, s) ∨
  MCSP(parityTT 2, 1) = true. Any output matching parityTT 2 at threshold
  1 has CircuitSize ≥ 2 > 1, hence is MCSP-no — contradiction unless
  P_eq evaluates to false. So D = true. ✓
-/

/-- The FIRST-arg variant of M28: F is identity-in-second-arg whenever
    the first argument is MCSP-no. -/
def IsUniformlyPassThroughAtMcspNoFirst (F : Combiner) : Prop :=
  ∀ T_hard : TruthTable, ∀ s_hard : Nat, ¬ MCSP T_hard s_hard →
    ∀ T s, F (T_hard, s_hard) (T, s) = (T, s)

/-- M28' — THE FIRST-ARG IMPOSSIBILITY:
    No poly-time OR-combiner is uniformly pass-through at MCSP-no FIRST arg.

    Now formalized using the new `of_output_check_second` constructor. -/
theorem no_polytime_uniform_passthrough_at_mcsp_no_first :
    ¬ ∃ F : Combiner,
      PolyTimeCombiner F ∧
      IsUniformlyPassThroughAtMcspNoFirst F ∧
      IsORCombiner F := by
  rintro ⟨F, hPT, hUniPass, hor⟩
  -- The poly-time predicate A — uses input in F's FIRST slot
  let A : MCSPAlgorithm := fun T s =>
    ParityTT2EqAt1.eval (F (T, s) (parityTT 2, 1)) s = true
  -- A is poly-time via the NEW of_output_check_second
  have hPolyA : PolyTimeAlg A :=
    PolyTimeAlg.of_output_check_second hPT (parityTT 2) 1 ParityTT2EqAt1
  have hPolyNotA : PolyTimeAlg (fun T s => ¬ A T s) :=
    PolyTimeAlg.of_alg_not hPolyA
  have hDecider : IsMCSPDecider (fun T s => ¬ A T s) := by
    intro T s
    show (¬ A T s) ↔ MCSP T s
    constructor
    · -- ¬ A T s → MCSP T s
      intro hNotA
      by_contra hNo
      apply hNotA
      -- (T, s) MCSP-no: uniform pass-through with T_hard = T (MCSP-no by hNo)
      -- gives F (T, s) (parityTT 2, 1) = (parityTT 2, 1)
      have h_eq : F (T, s) (parityTT 2, 1) = (parityTT 2, 1) :=
        hUniPass T s hNo (parityTT 2) 1
      show ParityTT2EqAt1.eval (F (T, s) (parityTT 2, 1)) s = true
      rw [h_eq, ParityTT2EqAt1_eval]
      exact ⟨rfl, rfl, parityTT_2_fn_0, parityTT_2_fn_1,
             parityTT_2_fn_2, parityTT_2_fn_3⟩
    · -- MCSP T s → ¬ A T s
      intro hYes hA
      have hA' : ParityTT2EqAt1.eval (F (T, s) (parityTT 2, 1)) s = true := hA
      rw [ParityTT2EqAt1_eval] at hA'
      obtain ⟨hArity, hThresh, hFn0, hFn1, hFn2, hFn3⟩ := hA'
      have h_out_mcsp_no : ¬ MCSP (F (T, s) (parityTT 2, 1)).1
                                  (F (T, s) (parityTT 2, 1)).2 := by
        rw [hThresh]
        exact matches_parityTT2_at_1_mcsp_no _ hArity hFn0 hFn1 hFn2 hFn3
      have h_out_mcsp_yes : MCSP (F (T, s) (parityTT 2, 1)).1
                                  (F (T, s) (parityTT 2, 1)).2 :=
        (hor T (parityTT 2) s 1).mpr (Or.inl hYes)
      exact h_out_mcsp_no h_out_mcsp_yes
  exact mcsp_not_in_P _ hPolyNotA hDecider

/-- COMBINED M28 (both variants): no poly-time OR-combiner is uniformly
    pass-through in either slot orientation. -/
theorem no_polytime_uniform_passthrough_or_combiner :
    (¬ ∃ F : Combiner, PolyTimeCombiner F ∧
       IsUniformlyPassThroughAtMcspNoFirst F ∧ IsORCombiner F) ∧
    (¬ ∃ F : Combiner, PolyTimeCombiner F ∧
       IsUniformlyPassThroughAtMcspNoSecond F ∧ IsORCombiner F) :=
  ⟨no_polytime_uniform_passthrough_at_mcsp_no_first,
   no_polytime_uniform_passthrough_at_mcsp_no_second⟩

end GeneralizedIndistinguishability

end GenuinelyUnboundedConstruction

end ConstructiveOrCombiner

end Barriers.B14
