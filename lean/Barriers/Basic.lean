/-
  Basic axiomatic framework for complexity theory.

  We treat complexity classes abstractly: languages are subsets of bitstrings,
  complexity classes are sets of languages, and we axiomatize the structure
  we need (P, NP, time hierarchies, etc.) without actually constructing
  Turing machines in Lean.

  This is sufficient for formalizing the *statements* of barriers — and
  for proving the few barriers that have logical (rather than complexity-
  theoretic) content.
-/

namespace Barriers

/-- A language is a set of bitstrings. -/
abbrev Lang := List Bool → Prop

/-- A complexity class is a set of languages. -/
abbrev Class := Lang → Prop

/-- Polynomially-bounded function: there exist constants a, c with f(n) ≤ a·n^c + a. -/
def IsPoly (f : Nat → Nat) : Prop :=
  ∃ a c : Nat, ∀ n, f n ≤ a * n^c + a

/-- DTIME(t): languages decidable in time O(t(n)).
    We axiomatize this rather than build TMs. -/
opaque DTIME : (Nat → Nat) → Class

/-- NTIME(t): languages decidable nondeterministically in time O(t(n)). -/
opaque NTIME : (Nat → Nat) → Class

/-- P = ⋃_k DTIME(n^k). -/
def P : Class := fun L => ∃ f, IsPoly f ∧ DTIME f L

/-- NP = ⋃_k NTIME(n^k). -/
def NP : Class := fun L => ∃ f, IsPoly f ∧ NTIME f L

/-- SIZE(s): languages decidable by circuits of size s(n). -/
opaque SIZE : (Nat → Nat) → Class

/-- P/poly = ⋃_k SIZE(n^k). -/
def Ppoly : Class := fun L => ∃ f, IsPoly f ∧ SIZE f L

/-- The polynomial hierarchy. We just need level-k existence. -/
opaque SigmaP : Nat → Class

/-- PH = ⋃_k Σ_k^p. -/
def PH : Class := fun L => ∃ k, SigmaP k L

/-- DTIME inclusion is monotone in the time bound. (Axiom.) -/
axiom DTIME_mono {f g : Nat → Nat} (h : ∀ n, f n ≤ g n) {L : Lang} :
  DTIME f L → DTIME g L

/-- P contains every fixed polynomial level. -/
theorem DTIME_subset_P (k : Nat) (L : Lang) (h : DTIME (fun n => n^k + 1) L) : P L := by
  refine ⟨fun n => n^k + 1, ?_, h⟩
  exact ⟨1, k, fun n => by simp [Nat.one_mul]⟩

/-- A separating problem witnesses that NP ⊄ DTIME(t). -/
def Separator (t : Nat → Nat) (L : Lang) : Prop :=
  NP L ∧ ¬ DTIME t L

end Barriers
