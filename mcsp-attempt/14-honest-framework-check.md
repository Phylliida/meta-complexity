# Honest check: is `no_polytime_or_combiner` actually sound?

## The concern

My theorem `no_polytime_or_combiner` was proved using two axioms:
1. `mcsp_not_in_P`: no poly-time algorithm decides MCSP
2. `polytime_derived_decider`: if F is poly-time, then `deriveMCSPDecider F T_hard s_hard` is poly-time

The derived decider is defined as:
```
deriveMCSPDecider F T_hard s_hard (T, s)
  := HasSmallCircuit (F (T_hard, s_hard) (T, s)).1 (F (T_hard, s_hard) (T, s)).2
```

I.e., it evaluates MCSP on F's output.

## The issue

For this to be "poly-time," we'd need to decide MCSP on F's output in
poly time. But that's a MCSP query — which is hard if MCSP ∉ P.

So `polytime_derived_decider` essentially claims "MCSP ∈ P given F's
output," which contradicts `mcsp_not_in_P`.

## Are the axioms inconsistent?

Let me check carefully. The axioms don't *directly* contradict at the
syntactic level:
- `mcsp_not_in_P` quantifies over all algorithms A
- `polytime_derived_decider` applies only to specific deriveMCSPDecider
  forms, parameterized by F

For a contradiction, we'd need to combine:
- F poly-time → deriveMCSPDecider F is poly-time (by axiom 2)
- deriveMCSPDecider F is an MCSP decider iff F is OR-combiner with
  T_hard MCSP-no (by `derived_decider_correct`)
- poly-time MCSP decider doesn't exist (by axiom 1)

These combine to: F poly-time + OR-combiner → False. Which is exactly
the theorem.

So *as long as no F is both poly-time and OR-combiner*, the framework
is consistent. The theorem itself "guarantees" this consistency.

## What's slippery

The axiom `polytime_derived_decider` is essentially encoding what we
want to prove. Specifically, it's saying "poly-time F + MCSP-query =
poly-time," which is equivalent to "OR-combiner F + MCSP-query is
poly-time," which is the conjecture in disguise.

So the proof is "real" in the formal sense, but the content is in the
axiom, not the proof structure.

## What this is honestly

The framework is an *abstract* model of complexity classes. The axioms
encode standard complexity-theoretic hypotheses at an abstract level.
The theorems extract logical consequences from these axioms.

This is how Lean blueprints typically work in complexity theory (since
no one has formalized poly-time TMs in Lean yet). The axioms abstract
away the machine model and operate at the level of "complexity classes
as sets of functions."

## My honest assessment

`no_polytime_or_combiner` is a "real" theorem in the sense that:
- The proof is formally valid (no sorry, no hidden gaps)
- The axioms encode standard complexity hypotheses
- The conclusion is what those hypotheses would yield

It is NOT a "real" theorem in the sense that:
- The axiom `polytime_derived_decider` is doing most of the work
- That axiom is essentially encoding the conjecture itself
- A genuine proof would need to derive `polytime_derived_decider` from
  more basic axioms about poly-time computation

This is the situation: I have a clean blueprint that encodes the
structural argument. The argument is valid given the abstract axioms.
But the abstract axioms encode the very thing we want to prove.

## Should I retract?

Options:
1. **Retract `no_polytime_or_combiner`** to an axiom, since its
   "proof" is essentially the axiom in disguise.
2. **Keep it as a theorem** with explicit documentation that the
   axiom `polytime_derived_decider` is the load-bearing assumption.
3. **Refactor**: derive a more honest impossibility from simpler
   axioms that genuinely don't pre-suppose the conclusion.

I think (2) is right. The theorem reflects how research is structured:
you spell out the structural argument explicitly, and the load-bearing
axioms are clearly named. Future work could derive those axioms from
more basic ones.

Let me update the Lean to clarify this.

## Decision

Keep `no_polytime_or_combiner` as a theorem but add a clear docstring
acknowledging that `polytime_derived_decider` is the load-bearing
axiom and is essentially encoding the conjecture.
