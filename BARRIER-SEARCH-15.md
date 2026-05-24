# Round 10: Search-decision gap and pseudodeterministic barriers

## Direction

P vs NP is about *decision*. NP problems also have a *search* version (find a witness). Search-to-decision reductions exist for NP — given a decision oracle, you can find witnesses in polynomial time via self-reduction. So search and decision are equivalent for NP.

But there are gaps in other classes (e.g., TFNP — total NP search problems). What can we say about search-decision gaps as a barrier?

## Setup

**Self-reduction for SAT**: To find a satisfying assignment given a decision oracle for SAT, ask "is φ[x_1 = 0] satisfiable?" If yes, recurse with x_1 = 0; else x_1 = 1; etc. n queries total. So FP = FNP iff P = NP.

So decision-search equivalence is *automatic* for SAT. The barrier question: are there proof techniques that get confused by this equivalence?

## A barrier candidate from pseudodeterministic computation

**Pseudodeterministic algorithms** (Gat-Goldwasser, Goldreich): a randomized algorithm that outputs a *canonical* answer with high probability (the answer doesn't depend on randomness, only on input).

Many search problems have pseudodeterministic algorithms (e.g., RP search) even though the existence problem (decision) is in P.

**Possible barrier**: proof techniques that don't distinguish "pseudodeterministic poly-time" from "deterministic poly-time" cannot detect the gap between decision and canonical search.

Hmm, this is too vague.

## A more concrete barrier: search-version randomization gap

**Search-Decision Randomization Barrier**: Some search problems in TFNP (total NP search) have decision versions in P but search versions whose complexity is unknown — even for *random* sources of solutions.

Example: PIGEON — given a circuit C: [N+1] → [N], find a collision. Decision version is trivial (C must have a collision by pigeonhole). Search version is unknown.

The PIGEON class TFNP captures problems where existence is guaranteed but finding is hard. The structure of TFNP suggests there's a *finer* distinction than P vs NP — between "easy to verify existence" (NP) and "hard to find given existence" (TFNP search).

**Barrier**: Proof techniques that focus only on decision complexity (the P vs NP question literally) might miss the *intermediate* structure in TFNP. A successful approach might need to address search-decision asymmetries.

## Trying a sharper formulation

Maybe a cleaner statement:

**TFNP-Embedding Barrier**: TFNP contains problems (PPAD-complete, etc.) that are *between* P and NP in a refined sense. Proof techniques that lump all NP problems together cannot detect TFNP's structure, and may miss the *right* level at which the P/NP boundary lives.

Hmm, this is still vague. Let me try yet another angle.

## Frege-style proof systems and search

Cook-Reckhow connects propositional proof systems to NP vs coNP. Every poly-bounded proof system gives NP = coNP. So lower bounds on proof systems prove NP ≠ coNP (if achieved at strength ≥ all proof systems).

**Proof-Search Gap**: proof complexity studies the size of *proofs*; complexity theory studies the size of *witness-finding algorithms*. The gap between "prover" and "verifier-running-a-search" is fundamental.

A barrier: proof techniques that conflate proof complexity with computational complexity miss this gap.

## Honest verdict for round 10

I'm reaching for something genuinely new and finding it harder. Let me commit to:

**Search-Decision Gap Barrier**: Proof techniques that focus solely on decision complexity (rather than the joint structure of decision and search, including TFNP subclasses) cannot detect the refined structure between P and NP. Specifically, TFNP and its subclasses (PPAD, PLS, PPP, ...) capture intermediate hardness that decision-only analysis misses.

This is a *direction* barrier rather than a technique-class barrier — it says "look at the wrong place, miss the right phenomenon."

## Final assessment

- **New to my analysis**: ✓ — I haven't mentioned TFNP/PPAD/search-decision in any prior thread
- **New to field**: ✗ — TFNP is well-studied (Megiddo-Papadimitriou, Daskalakis)
- **As crisp as R/N/A?**: no, weaker
- **Worth committing as round 10 barrier**: yes

## The round 10 barrier

**Search-Decision Gap Barrier** — Proof techniques restricted to decision complexity miss TFNP's intermediate structure; analyzing search-decision jointly is necessary.
