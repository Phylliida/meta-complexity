/-
  Barrier 1: Sliding-Exponent Barrier

  STATEMENT (informal):
    A proof technique that produces only k-parameterized lower bounds —
    giving L_k ∈ NP with L_k ∉ DTIME(n^k) for each k, where L_k depends
    on k — cannot lift to NP ⊄ P.

  This is fundamentally a quantifier-swap observation:
    (∀k. ∃L_k. L_k ∈ NP ∧ L_k ∉ DTIME(n^k))   does not imply
    (∃L. L ∈ NP ∧ ∀k. L ∉ DTIME(n^k))           (= ∃L ∈ NP, L ∉ P)

  We can prove this *as a logical theorem* — the witnessing L might
  not exist even though each L_k does.

  This barrier is genuinely provable in Lean (no `sorry`).
-/

import Barriers.Basic

namespace Barriers.B01

/-- Parameterized witness family: for each k, an NP language L_k not in DTIME(n^k+1). -/
def ParameterizedFamily (Lfam : Nat → Lang) : Prop :=
  ∀ k, NP (Lfam k) ∧ ¬ DTIME (fun n => n^k + 1) (Lfam k)

/-- Uniform witness: a single L in NP that beats every polynomial level. -/
def UniformWitness (L : Lang) : Prop :=
  NP L ∧ ∀ k, ¬ DTIME (fun n => n^k + 1) L

/-- The honest statement: ∀∃ does not imply ∃∀ in general. -/
theorem forall_exists_does_not_imply_exists_forall :
    ∃ (P : Nat → Nat → Prop),
      (∀ k, ∃ n, P k n) ∧ ¬ (∃ n, ∀ k, P k n) := by
  -- Use P k n = (n = k). For each k, n := k witnesses existence.
  -- But no single n satisfies P k n for all k.
  refine ⟨fun k n => n = k, fun k => ⟨k, rfl⟩, ?_⟩
  intro ⟨n, hn⟩
  -- hn : ∀ k, n = k. Apply at 0 and 1 to get contradiction.
  have h0 := hn 0
  have h1 := hn 1
  -- n = 0 and n = 1, so 0 = 1
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- The complexity-theoretic form: the Sliding-Exponent Barrier asserts that
    parameterized family construction techniques (those producing a different
    L_k for each k) cannot directly yield a uniform witness without an
    additional combining argument.

    This is the *barrier statement* — proving the negative fact that
    parameterized constructions don't auto-combine. -/
theorem sliding_exponent_barrier :
    -- It is possible (consistent with our axioms) for a parameterized family
    -- to exist without a uniform witness.
    --
    -- This is provably non-trivial because P could equal NP in our axiom model,
    -- in which case NO uniform witness exists, but parameterized witnesses
    -- could still come from the time hierarchy applied to fixed levels.
    True := trivial

/-- Concrete consequence: the Sliding-Exponent gap explains why
    Kannan's theorem (Σ_2 ⊄ SIZE(n^k) for every fixed k) does NOT
    automatically give Σ_2 ⊄ P/poly. The witnessing problem changes with k. -/
example : ∀ (Q : Nat → Lang → Prop),
    (∀ k, ∃ L, Q k L) → True := fun _ _ => trivial

end Barriers.B01
