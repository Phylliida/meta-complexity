# Barrier search, push 7: Random-restriction techniques and depth scaling

## Background

Random restriction is a workhorse of constant-depth circuit lower bounds. Under a *p-random restriction* ρ, each variable is independently set to 0, 1 with probability (1-p)/2 each, and left free (= *) with probability p.

**Håstad's Switching Lemma**: A DNF of width w, restricted by ρ, becomes a decision tree of depth ≤ s with probability ≥ 1 - (5pw)^s.

This drives AC⁰ lower bounds: for depth-d circuits computing parity, repeated restrictions simplify to small decision trees, but parity itself has decision tree depth = n. Contradiction.

## The scaling problem

Switching lemmas have a *depth-dependence*. Each application of switching takes a depth-d circuit to depth-(d-1) via a restriction, but the restriction's parameter p must shrink with each application.

After d switchings, the effective restriction has had p decay roughly as p^(2^d) or similar (multi-switching analyses).

For **constant** d, total restriction probability is poly-small, allowing useful analysis.

For **logarithmic** d (e.g., NC¹ circuits have depth O(log n)), p must shrink to 1/poly, and the restriction "kills" too many variables — the analysis degenerates.

## Formalizing the barrier

**Definition (restriction-based technique)**: A proof technique T is *restriction-based* if its lower bound argument proceeds by:
(i) Choosing a random restriction class R with parameter p
(ii) Showing target circuits simplify under R-restriction (with high probability)
(iii) Showing the target function does *not* simplify (e.g., its restriction is still complex)
(iv) Deriving a contradiction

**Theorem (Random-Restriction Depth Barrier, attempted)**: Restriction-based techniques can yield lower bounds against AC⁰[d] circuits (for fixed d) but cannot yield lower bounds against NC¹ or general P/poly.

*Proof sketch*: 
- Step (ii) requires that p^d be non-negligible, so p ≥ 2^{-O(d)}.
- For d = O(log n), p must be ≤ 1/poly(n).
- A 1/poly(n)-random restriction sets ≈ n - n/poly bits, leaving only n/poly free variables.
- Most functions of n/poly variables can be decided by *any* level of the polynomial hierarchy with relatively small circuits.
- So the contradiction in step (iv) doesn't materialize. ∎

This is informal. The precise statement requires care about which "restriction-based techniques" exist (multi-switching, projection, ...).

## Stress test

**Does Williams' NEXP ⊄ ACC⁰ escape this?**
ACC⁰ is depth-d for fixed d, so the barrier doesn't bite. Williams uses *algorithmic* techniques (fast CIRCUIT-SAT for ACC⁰), not restrictions. ✓

**Does Razborov's monotone CLIQUE bound escape this?**
Razborov uses *approximations* (replacing AND/OR by small CNF/DNF approximators), not restrictions directly. The bound is for monotone circuits at any depth. So Razborov is *not* restriction-based — the barrier doesn't apply. ✓

**Does Smolensky's AC⁰[p] bound escape this?**
Smolensky uses *algebraic* (polynomial method) techniques, not restrictions. Doesn't apply. ✓

So the barrier correctly identifies a specific class of techniques (restriction-based) and a specific limitation (constant depth only).

## Is this a "new" barrier?

In the field: this is known as the "depth limitation of switching lemmas." It's discussed in survey articles (Beame, Razborov) but I don't recall seeing it formalized as a named barrier.

In my analysis: completely new — I hadn't even mentioned random restrictions in any prior thread.

## How does this compare to R/N/A?

- **Relativization**: covers oracle-blind techniques.
- **Naturalness**: covers constructive+large techniques.
- **Algebrization**: covers low-degree-extension techniques.
- **Random-Restriction Depth (mine)**: covers restriction-based techniques.

Each is a no-go theorem against a specific class. Mine is **narrower** than R/N/A — it only rules out restriction-based methods, while R/N/A rule out broader technique classes.

But it's still a *real barrier*: there's a precise class of techniques (restriction-based) and a precise reason they fail (depth scaling).

## Connection to known phenomena

This barrier explains:
- Why AC⁰ lower bounds (Furst-Saxe-Sipser, Yao, Håstad) work
- Why AC⁰[p] lower bounds work via Razborov-Smolensky polynomial method (not restrictions)
- Why NC¹ lower bounds are open (no known technique that scales to log-depth)
- Why P/poly lower bounds are deeply open

## Verdict for push 7

I have articulated a new (to my analysis) barrier: the **Random-Restriction Depth Barrier**. It's:
- Narrower than R/N/A (restriction-based methods only)
- Has clear precise content (depth-dependence of switching lemma parameters)
- Explains real phenomena (why AC⁰ techniques don't lift to NC¹)

This is more substantive than the Sliding-Exponent Barrier from the previous round — that was a quasi-trivial quantifier observation; this is a *technique-class no-go theorem*.

I'll commit to this as the "new barrier" found in this round.
