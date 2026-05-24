# Thread A: Naive SAT → MCSP reduction

## The naive idea

Given a 3-SAT instance φ with n variables and m clauses, want to construct
(T, s) such that φ is satisfiable iff T has a circuit of size ≤ s.

**Attempt A1**: Let T_φ be the truth table of the *Boolean function f_φ*
defined by:
- f_φ : {0,1}^n → {0,1}
- f_φ(x) = 1 iff x satisfies φ

Then "f_φ has a small circuit" iff "the set of satisfying assignments has
small description complexity."

**Issues**:
- |T_φ| = 2^n. For SAT instance of size m = poly(n), this is *exponential
  in input size*. So even outputting T_φ takes exponential time. Not a
  poly-time reduction.

**Verdict**: A1 dies on length blowup as expected.

## Attempt A2: encode small SAT instances directly

What if we restrict to SAT instances with small n, where 2^n is poly in
the original input size? E.g., SAT on log(N) variables has truth table
of size 2^{log N} = N, polynomial.

But: SAT on log(N) variables is *trivially* in P (try all 2^{log N} = N
assignments). So this reduction would reduce a trivial problem to MCSP —
useless for showing NP-hardness.

**Verdict**: A2 trivializes.

## Attempt A3: padded reduction

Pad the SAT instance: given φ of size m, embed it in a SAT instance φ'
of size 2^O(√m) by adding dummy variables. Now log(|φ'|) = O(√m), so
SAT on log(|φ'|) variables is hard... but the truth table is still
2^{log |φ'|} = |φ'| = 2^O(√m), and the original φ corresponds to a
*specific* part of φ' — extracting "is φ satisfiable" from "is φ'
satisfiable" requires solving SAT for the embedded structure, which is
what we started with.

**Verdict**: A3 either trivializes or doesn't relate to original φ.

## Attempt A4: use a different encoding

What if T encodes something other than the truth table of f_φ? E.g.,
T encodes the *characteristic function of a SAT-related set*?

For instance: let T be the truth table of the function:
  g_φ(c) = 1 iff c is a satisfying assignment of φ

This is just f_φ in disguise. Same problem.

What about:
  h_φ(i) = i-th bit of "lexicographically smallest satisfying assignment of φ"

This requires the satisfying assignment to be unique or canonical. For
φ ∈ SAT, h_φ is well-defined (output the smallest sat assignment, lex
order); for φ ∉ SAT, h_φ is undefined.

Can we relate "h_φ has small circuit" to "φ ∈ SAT"? Hmm:
- If φ ∈ SAT, then h_φ exists and is well-defined. Its circuit complexity
  depends on the structure of φ, but is at most 2^n / n (max circuit
  complexity).
- If φ ∉ SAT, h_φ is undefined. We need to define it somehow.

This doesn't naturally give a reduction.

## Attempt A5: meta-reduction via promise problem

Promise: assume each φ has a *unique* satisfying assignment if any.
(This is the "UNIQUE-SAT" promise variant — Valiant-Vazirani 1985: SAT
randomly reduces to UNIQUE-SAT.)

Now h_φ is well-defined under the promise.

For UNIQUE-SAT, want to reduce to MCSP:
- If φ has unique sat assignment a*, then h_φ(i) = i-th bit of a*. This
  is just a "constant function": h_φ outputs a*[i] for input i. Circuit
  complexity: O(n) (just look up).
- If φ has no sat assignment, h_φ is undefined — we have to put *something*
  in T.

The trick we want: under the promise, the truth table T has small
circuit iff φ is satisfiable.

But: even if we could carefully set T so that "T has small circuit"
characterizes satisfiability, the *promise* itself isn't poly-time
verifiable. So we'd have an NP-hardness reduction *under promise* but
not in the standard sense.

This is essentially what Hirahara/Allender/Hirahara do — they work with
promise problems or randomized reductions.

**Verdict**: A5 requires breaking out of standard poly-time many-one
reductions into the promise / randomized setting.

## What dies and why

The fundamental obstruction:
- MCSP input has truth-table length N = 2^n where n = number of variables
  of underlying Boolean function.
- SAT input has length m = number of clauses + variables.
- Direct reduction would need m ≈ N up to polynomial, i.e., the SAT
  instance must somehow encode a 2^n-length truth table.
- But poly(m) ≪ 2^n in general. The reduction must be *clever* — using
  structure, not naive embedding.

**Where this fails**: every naive embedding either blows up exponentially
or trivializes. A successful reduction must:
1. Use a *small* SAT instance (poly in N)
2. Such that φ ∈ SAT iff a *related truth table T_φ* has small circuit

The "related" relation is where all the cleverness must go.

## Honest verdict

Thread A dies as expected. The length blowup is the canonical obstruction.
Standard textbook NP-hardness reductions don't work for MCSP.

This is *why* MCSP NP-hardness is open: there's no natural reduction
template that fits.
