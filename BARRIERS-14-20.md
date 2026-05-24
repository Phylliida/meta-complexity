# Additional barriers 14-20 (note-only, not formalized)

Notes on additional barriers identified but not yet pushed into Lean. Each
is a real barrier in the field; expansion into research files / Lean
formalization is a future project.

---

## 14. Algebrization Barrier (Aaronson-Wigderson 2008)

**Statement**: Any proof technique that holds relative to *algebraic
extensions* of arbitrary oracles cannot resolve P vs NP. Algebraic
extensions: replace a Boolean oracle f: {0,1}^n → {0,1} with a low-degree
polynomial extension f̃: 𝔽^n → 𝔽 over a finite field 𝔽 of large
characteristic.

**Why it's a barrier**: IP = PSPACE *algebrizes* (the sumcheck protocol
uses low-degree extensions essentially). NEXP ⊄ ACC⁰ (Williams) does *not*
algebrize — it uses a specific non-algebraic ingredient.

**Status**: One of the canonical "big three" barriers (with relativization
and naturalness). Subsumes most arithmetization-based techniques.

**Distinguishing from Quantum-Relativization (B4)**: algebrization is over
algebraic extensions; quantum relativization is over quantum oracles.
Different but related — both go beyond classical oracle relativization.

---

## 15. Sum-of-Squares (SOS) Hierarchy Saturation

**Statement**: The SOS hierarchy gives a sequence of semi-definite relaxations
of increasing degree d. SOS-d captures degree-d "pseudo-distribution"
reasoning. There are explicit polynomials f for which:
- SOS-d cannot refute f = 0 (no degree-d SOS refutation exists)
- SOS-d takes time n^O(d) to find

For random k-CSPs: SOS-O(log n) doesn't certify unsatisfiability
(Schoenebeck 2008, Barak-Hopkins-Kelner-Kothari-Moitra-Potechin).

**Why it's a barrier**: SOS is a uniformly strong proof system for
polynomial inequalities, subsuming many SDP-based algorithms. If SOS-d
gives only n^O(d) time, super-polynomial bounds via SOS require
super-polynomial degree, which loses uniformity.

**Status**: Active area (Hopkins-Lovett, KMOW, ...). Specific lower bound
theorems exist for clique, k-CSP, others.

---

## 16. Unique Games-Conditional (UGC) Circularity

**Statement**: Khot's Unique Games Conjecture (2002), if true, implies
optimal NP-hardness of approximation for many problems (MAX-CUT, vertex
cover, etc.). But UGC ⇒ P ≠ NP (it implies hardness of approximation,
which is super-polynomial-hard for SAT-equivalents).

**Why it's a barrier**: Like SETH, UGC-conditional results assume a
hypothesis at least as strong as their conclusion when applied to P vs NP.
This is the **Fine-Grained Circularity Barrier (B7)** in another flavor —
"approximation circularity."

**Status**: UGC is unresolved. Both UGC and ¬UGC are consistent with
current knowledge.

---

## 17. Statistical-Query (SQ) Barrier

**Statement**: In the SQ model (Kearns 1998), learning algorithms access
the target distribution only through expected-value queries (not labeled
samples). SQ lower bounds:
- Provably exist for noisy parity (Blum-Furst-Jackson-Sakai-Yang)
- Provably block efficient learning of some functions in poly-size circuits
- *Do not lift* to general PAC-learning lower bounds

**Why it's a barrier**: SQ-only techniques are weaker than PAC-learning.
A proof of P ≠ NP via "statistical-query argues about hardness" cannot
work because:
- SQ lower bounds don't imply PAC lower bounds
- SQ doesn't capture full computational power (no use of correlations
  across samples)

**Status**: Active in algorithmic statistics and ML theory (Diakonikolas
et al.). Recent work on SQ-completeness of meta-learning problems.

---

## 18. Pseudorandomness-Hardness Duality Barrier (KIY-style)

**Statement**: Impagliazzo-Wigderson 1997: sufficient hardness ⇒
derandomization (P = BPP if EXP requires exponential-size circuits).
Kabanets-Impagliazzo 2004: derandomizing PIT (polynomial identity testing)
requires proving lower bounds.

So hardness and pseudorandomness are tightly coupled. *Proving* hardness
via PRG-based methods runs into a circular obstacle: you need PRGs that
exist *only if* the lower bounds you're trying to prove already hold.

**Why it's a barrier**: Pseudorandomness-based proof techniques for lower
bounds face self-reference: the technique works iff the conclusion holds.

**Status**: A meta-observation rather than a no-go theorem. Williams'
algorithmic method works around this by using "easy witness" lemma
(Impagliazzo-Kabanets-Wigderson) which decouples PRG existence from the
specific lower bound being proved.

---

## 19. Direct-Sum / Direct-Product Saturation in Communication Complexity

**Statement**: For 2-party functions f, the communication complexity of
"compute k independent copies of f" should heuristically be ≥ k · CC(f).
This is known as *strong direct product*. It is provably *false* in
general — there are functions where k copies are only slightly harder
than one.

**Why it's a barrier**: Techniques for proving lower bounds via direct
product fail when the product doesn't scale linearly. The "average-case
amplification" route gets blocked.

**Status**: Active area (Sherstov, Klauck-Špalek-de Wolf). Specific
direct-product theorems hold for restricted classes (e.g., information
complexity gives partial direct product).

---

## 20. Lossless-Condenser / Extractor Construction Barrier

**Statement**: Explicit constructions of seedless randomness extractors,
condensers, and dispersers face known parameter barriers — specific entropy
thresholds that have proven hard to push past despite decades of effort.

**Connection to P vs NP**: Extractors connect to pseudorandomness, which
connects to derandomization, which connects to circuit lower bounds.
Improvements in extractor parameters would yield improved lower bounds
*conditionally*; the converse also holds.

**Why it's a barrier**: The construction-vs-extraction tradeoff is sharp.
Pushing past it is essentially the same problem as proving the related
lower bounds.

**Status**: Active. Recent breakthroughs (Chattopadhyay-Zuckerman two-source
extractor, 2016, and follow-ups) but the residual parameters remain hard.

---

## Summary

Adding 14-20 to the previous 13, we now have 20 distinct barrier-style
observations. They span:

- Classical relativization (BGS) — implicit
- Algebrization (B14)
- Naturalness (R-R) — implicit
- Quantum extensions (B4)
- Technique-specific limits: switching depth (B2), lifting (B5), SOS (B15),
  monotone (B11), time-space (B12), SQ (B17), extractors (B20)
- Reduction-class no-go: WCAC (B3), black-box (B13)
- Internal-to-program: GCT occurrence (B6)
- Magnification: hardness magnification (B8), KIY duality (B18)
- Meta-mathematical: strength mismatch (B9)
- Circularity: SETH (B7), UGC (B16)
- Quantifier/structural: sliding-exponent (B1)
- Framing: search-decision (B10)
- Information-theoretic: direct-product (B19)

Each is a real barrier the field has identified. None are new contributions.
Together they map the territory remarkably well — any successful P vs NP
proof must thread *all* of these.
