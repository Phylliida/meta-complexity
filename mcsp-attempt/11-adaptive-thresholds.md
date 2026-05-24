# Pushing into adaptive thresholds

## The setup change

In all my prior impossibility theorems, F's threshold `(F output).2` was
either:
- Independent of (T_1, T_2) — concat case, threshold-independent case
- OR not assumed at all (just F is poly-time)

Now I want to consider F where the threshold is genuinely adaptive:
`threshold(T_1, T_2, s_1, s_2)` computed in poly-time from all four
arguments.

This is the hardest case structurally. Let me work out what we know.

## What does max-preserving + adaptive give?

My already-proven theorem `max_preserving_OR_gives_circuit_lower_bound`
gives: if F is max-preserving + OR-combiner, then for fixed T_small
(MCSP-yes), the function `G(T) := threshold(T_small, T, s_small, s_2)`
satisfies:
  G(T) ≥ CircuitSize(T) - c

So G is a **poly-time lower bound on CircuitSize**, up to additive c.

**This is a real consequence of max-preserving + OR-combiner**, regardless
of whether F's threshold is adaptive or not.

## What we'd need for full impossibility

To get a contradiction (i.e., to prove no max-preserving F can be an OR
combiner), we'd need to derive an unconditional contradiction from "G is
a poly-time lower bound."

But: G is a *one-sided* approximator. It tells us "CircuitSize T ≥ G(T) - c"
but says nothing about the upper direction.

Poly-time one-sided approximators of CircuitSize: are these known to be
impossible? Let me think.

A poly-time `G` satisfying G(T) ≥ CircuitSize(T) - c for all T means we
have a poly-time computable certifying witness for hard truth tables.
Specifically: for any T, we know CircuitSize(T) is at least G(T) - c.

For a random truth table T, CircuitSize(T) ≈ 2^n/n with high probability.
So G(T) ≥ 2^n/n - c for most T. G being poly-time computable means
G(T) is one specific value; for it to be ≥ 2^n/n on most T, G must be
"big enough" everywhere on hard T's.

But G is also bounded by F's output length: G(T) ≤ poly(|T|) = poly(N).

Wait — `poly(N)` and `2^n/n = N/log N` are both poly(N) when measured
in terms of input size N = 2^n. So no contradiction from this.

Hmm.

So the bare "poly-time lower bound on CircuitSize" doesn't immediately
contradict. The full conjecture (no adaptive max-preserving OR combiner)
genuinely needs more.

## What additional structure would let us close?

**Sum-boundedness** of F's output:
`CircuitSize((F output).1) ≤ CircuitSize T_1 + CircuitSize T_2 + c`

This is a natural structural assumption — concat, bitwise-OR, XOR, etc.
all satisfy variants of it.

If F is sum-bounded, then in the OR-no case (T_1 = T_hard, T_2 = T_hard,
s = 0): MCSP(T_out, threshold) = F, so threshold < CircuitSize T_out.
And CircuitSize T_out ≤ 2 CircuitSize T_hard + c.

So threshold < 2 CircuitSize T_hard + c.

Combined with the lower bound from elsewhere: threshold ≥ CircuitSize T_hard - c
(via a max-preserving slice).

So we have: CircuitSize T_hard - c ≤ threshold ≤ 2 CircuitSize T_hard + c.

This is a **2x-multiplicative-approximation of CircuitSize**, in poly-time!

## The Gap-MCSP connection

A poly-time 2x-multiplicative approximation of CircuitSize is essentially
**Gap-MCSP at gap factor 2 in P**. By Hirahara's results, this has known
consequences:
- Eliminates Heuristica (Impagliazzo's world where P ≠ NP but easy on average)
- Various derandomization implications

So if F is max-preserving + sum-bounded + OR-combiner, then a known-difficult
algorithmic primitive (gap-MCSP) is in P.

## What I CAN prove rigorously in Lean

Let me formalize this:

**Theorem**: If F is max-preserving with constant c_1, sum-bounded with
constant c_2, and an OR-combiner, then there's a poly-time function
`approx : TruthTable → Nat` such that:
- approx(T) ≥ CircuitSize T - c_1
- approx(T) ≤ 2 * CircuitSize T + (c_1 + c_2)

(Approximation within multiplicative factor 2.)

This is a real theorem with a real proof. Let me Lean it.

## Why this is meaningful

We've moved from "no concat-style F works" to "no F satisfying [structural
conditions] works without giving us a known-hard algorithmic primitive."

The structural conditions (max-preserving + sum-bounded) cover a large
class of natural F constructions:
- concat (max-preserving, sum-bounded)
- bitwise OR/AND with appropriate threshold (sum-bounded; max-preserving
  for typical inputs)
- Most "natural" output structures

The conditional says: any such F that's an OR combiner is essentially
solving gap-MCSP, which has known weird consequences.

This is a real generalization beyond what I had before. Let me write it.
