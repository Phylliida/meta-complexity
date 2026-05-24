# Thread B: Williams-style — look for non-natural structural property of SAT

**Goal**: find a property P of Boolean functions such that
- (Constructive failure or largeness failure): the property isn't "natural" — it doesn't apply to a random function, or isn't poly-time decidable from the truth table
- (Useful): functions in P/poly *don't* have property P
- (SAT has it): the SAT predicate, viewed as a sequence of Boolean functions f_n, has property P

If I could exhibit such a P, I'd separate NP from P/poly, which separates NP from P (since P ⊆ P/poly).

## Candidate property: "hardness of self-reduction certificates"

Idea: SAT has a strong **downward self-reduction** structure: SAT on n vars reduces to SAT on n-1 vars by setting x_1=0 and x_1=1 and OR'ing. This branching gives a tree of depth n with 2^n leaves.

Suppose f ∈ P/poly via circuits C_n of size s(n) = poly(n). Then the self-reduction of f at level n can be "shortcut" by the circuit: instead of branching, evaluate C_n directly.

Define **shortcut depth** D(f, n) := the minimum, over circuits C_k for k ≤ n, of the max depth of self-reduction needed to confirm an output, where "confirm" means: every internal node either has a small witness or invokes a smaller circuit.

If f has poly-size circuits, D(f, n) ≤ poly(n) trivially (the circuit *is* the shortcut). The non-trivial direction is harder.

**Reality check**: this property is essentially "f has small circuits" reformulated. It's not telling me something new about SAT. Discard.

## Candidate property: incompressibility via *meta-complexity*

Recent work (Hirahara 2018, 2020) shows: if MCSP (Minimum Circuit Size Problem) is NP-hard under standard reductions, then EXP ≠ ZPP. And worst-case to average-case reductions for MCSP exist.

Key relation: MCSP asks "given truth table T and size s, does T have a circuit of size ≤ s?" If MCSP ∈ P, then a random function would *not* be hard (we could find small circuits when they exist). So MCSP ∈ P → most functions have small circuits? No, the opposite: MCSP ∈ P means we can *certify* the absence of small circuits, which would let us produce explicit hard functions. By counting, most functions need 2^n/n size, so MCSP ∈ P implies an algorithm producing hard truth tables → strong lower bounds.

This is the **Kabanets–Cai** observation: MCSP ∈ P would give us explicit functions outside P/poly. So MCSP is somehow "the question itself."

**A speculative angle**: maybe SAT and MCSP are *equivalent in difficulty* in a precise sense, and proving MCSP ∉ P is more tractable. But MCSP being NP-hard isn't even proven — and it's a meta-question of similar difficulty.

## Where Razborov–Rudich bites

If I have a property P that is:
- (Constructive) P(f) decidable in time 2^{O(n)} from the 2^n-bit truth table
- (Large) Pr_{random f}[P(f)] ≥ 1/poly(2^n)

then P breaks pseudorandom function families with security against poly-size adversaries. (R-R: such PRFs would be distinguishable by the property test.)

So a useful property to separate NP from P/poly must fail constructive *or* large.

**Constructive failure**: the property test runs in time > 2^{O(n)}. So we'd be using a "non-trivial" property to argue about poly-size circuits — feels heavy but is allowed.

**Largeness failure**: the property holds only on a tiny (sub-1/poly(2^n)) fraction of functions. SAT corresponds to *one specific* function per length, so this is fine — we just need a property that's rare yet provably absent from P/poly.

## A "rare property" candidate: rigidity

**Matrix rigidity** (Valiant): for matrix M, rigidity R_M(r) = min number of entries to change to reduce rank below r. High-rigidity matrices give circuit lower bounds for linear circuits. Valiant 1977: explicit n × n matrix with R_M(εn) ≥ n^{1+δ} would imply lower bounds against log-depth linear circuits.

Explicit rigidity remained open for decades. Then Alman–Williams (2017) and Dvir–Edelman (2017) *killed* candidate rigid matrices: Hadamard, Walsh–Hadamard, certain Toeplitz matrices have *low* rigidity, contradicting decades of belief. This is a *huge* lesson: we couldn't even tell which explicit matrices were rigid.

Lesson: properties we think distinguish "structured P/poly" from "explicit NP-style functions" might collapse. Caution.

## Step toward a real attempt: "anti-collapse" property

Define: a function f: {0,1}^n → {0,1} is **k-anti-collapse** if for every partition of [n] into A, B with |A|, |B| ≤ n - log k, the function f viewed as a 2^|A| × 2^|B| matrix has rank ≥ k.

This is essentially "high partial-rank from every angle." It implies communication complexity lower bounds (Mehlhorn–Schmidt: rank lower bound for det. comm. complexity).

- SAT-encoded-as-function: does SAT have high rank? The communication-complexity rank of disjointness (a coNP-complete function in comm. complexity) is high — there's a long line of work here. SAT, as a function, has high rank in many natural partitions.
- P/poly: if f ∈ P/poly with circuits C_n of size s, then *every* slice of f is computed by a circuit of size s with some inputs fixed. Hmm — circuit size doesn't directly bound matrix rank.

Counterexample: parity is in P (linear-size circuits) but as a 2^{n/2} × 2^{n/2} matrix, parity has full rank 2^{n/2}. So "high rank" doesn't separate P from non-P. Anti-collapse fails as a P/poly-distinguisher.

**Verdict**: anti-collapse property is too weak. Parity blocks it. Need something more refined — maybe combining rank with some structural condition.

## Reformulation: "rank of circuit gradient"

Look at a circuit C of size s. Its computation can be encoded by an arithmetization (replace AND with ×, OR with sum-minus-product). This gives a polynomial of degree ≤ s. The *gradient* of this polynomial has rank bounded by s.

If SAT's natural arithmetization has gradient rank ω(poly(n)), we're done. But: parity arithmetizes to ∏ (1 - 2x_i)... low degree, full rank? Hmm parity's degree is n, so the polynomial-degree intuition is off.

This is veering into GCT / algebraic complexity. Not making progress here.

**Verdict on Thread B**: no immediate breakthrough. The "right property" must be non-natural in a deep way — exploiting the *uniform* poly-time computability rather than just circuit size. (NEXP ⊄ ACC⁰ used uniformity essentially.)
