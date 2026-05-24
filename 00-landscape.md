# P vs NP: The Landscape (what I'm up against)

## Statement
P = NP? i.e., does every language decidable by a polynomial-time nondeterministic TM also have a deterministic polynomial-time algorithm? Equivalently: if a solution is verifiable in poly time, can it be *found* in poly time?

Most experts believe P ≠ NP. So to "solve" P vs NP, the most likely target is a proof that **P ≠ NP**.

## Known barriers (the graveyard of attempts)

Any proof of P ≠ NP must avoid all three:

1. **Relativization (Baker–Gill–Solovay, 1975).** ∃ oracle A: P^A = NP^A, and ∃ oracle B: P^B ≠ NP^B. So any proof technique that works the same with arbitrary oracles cannot decide P vs NP. Kills diagonalization-only arguments.

2. **Natural Proofs (Razborov–Rudich, 1997).** A "natural" lower-bound proof (one that gives a property which is *constructive* and *large* on random functions) would break standard cryptographic pseudorandom function families. So natural proofs against general circuits → no strong one-way functions exist. If we believe crypto, naturalness must fail.

3. **Algebrization (Aaronson–Wigderson, 2008).** Extends relativization to low-degree extensions. IP = PSPACE algebrizes; P ≠ NP does not algebrize (in the sense they need). New techniques must be *non-algebrizing*.

A successful proof must be:
- **Non-relativizing** (uses structure of computation, not just black-box queries)
- **Non-natural** (either non-constructive *or* not "large" — exploits some special property)
- **Non-algebrizing** (doesn't just rely on low-degree polynomial extensions)

## Known partial results / footholds

- **Time hierarchy**: TIME(n^k) ⊊ TIME(n^{k+1}). So P contains a strict hierarchy.
- **NEXP ⊄ ACC⁰** (Williams, 2011). Uses non-relativizing techniques (Impagliazzo–Kabanets–Wigderson). The *only* recent superpolynomial separation against a non-trivial uniform class.
- **Monotone circuit lower bounds** (Razborov 1985): CLIQUE requires exponential monotone circuits. But matching also requires exponential monotone circuits, and matching ∈ P. So monotone bounds don't directly imply non-monotone ones.
- **NP ⊄ SIZE(n^k)** for any fixed k (Kannan-style; even Σ₂ ⊄ SIZE(n^k)).

## Williams' approach (the most credible modern path)
"Algorithmic method": faster-than-trivial CIRCUIT-SAT algorithms imply circuit lower bounds. NEXP ⊄ ACC⁰ came from this. Scaling it to P ≠ NP would require breakthrough SAT algorithms that aren't known.

## Equivalent / promising frames I'll consider
- **Communication complexity** lifting (Göös–Pitassi–Watson, Raz–McKenzie) — lifting query lower bounds to communication lower bounds.
- **Proof complexity** — Resolution, Frege, etc. NP ≠ coNP would imply P ≠ NP (assuming NP ≠ coNP).
- **Geometric Complexity Theory** (Mulmuley–Sohoni) — uses representation theory to attack permanent vs determinant (VP ≠ VNP, the algebraic analogue). Massive program, no breakthrough yet.
- **Meta-complexity** — MCSP (Minimum Circuit Size Problem). Recent work (Hirahara, etc.) connects MCSP hardness to worst-case-to-average-case reductions.

## My plan of attack
I'll pursue three threads, knowing each is likely to dead-end:

1. **Thread A (Diagnostic)**: try a few "obvious" elementary approaches and watch them die against the barriers — useful to confirm the barriers really do bite, and to localize *where* they bite.
2. **Thread B (Williams-style + meta-complexity)**: look for a structural property of SAT that distinguishes it from problems with fast circuits.
3. **Thread C (A genuinely new angle)**: try to formulate a non-natural, non-relativizing, non-algebrizing property. The honest target.

Let's start.
