/-
  Barrier 4: Quantum-Relativization Barrier

  STATEMENT:
    A proof of P ≠ NP that holds relative to every quantum oracle is
    impossible: there exist quantum oracles A with P^A = NP^A.
    (Strengthens BGS to the quantum setting; Aaronson-Kuperberg.)
-/

import Barriers.Basic

namespace Barriers.B04

/-- A quantum oracle is an opaque type. -/
opaque QOracle : Type

/-- P relative to a quantum oracle. -/
opaque P_relQ : QOracle → Class

/-- NP relative to a quantum oracle. -/
opaque NP_relQ : QOracle → Class

/-- Class equality: extensional set equality. -/
def ClassEq (C D : Class) : Prop := ∀ L, C L ↔ D L

/-- BGS-quantum (Aaronson 2008): there exists a quantum oracle equating
    P and NP, and one separating them. We axiomatize the equating direction. -/
axiom exists_quantum_oracle_equating_P_NP :
  ∃ A : QOracle, ClassEq (P_relQ A) (NP_relQ A)

/-- A proof technique "quantum-relativizes" if its conclusion holds relative
    to every quantum oracle. -/
def QuantumRelativizing (claim : QOracle → Prop) : Prop :=
  ∀ A : QOracle, claim A

/-- The barrier: no quantum-relativizing proof can establish P ≠ NP. -/
theorem quantum_relativization_barrier :
    ¬ QuantumRelativizing (fun A => ¬ ClassEq (P_relQ A) (NP_relQ A)) := by
  intro hrel
  obtain ⟨A, hA⟩ := exists_quantum_oracle_equating_P_NP
  exact hrel A hA

end Barriers.B04
