# Thread B: Structural / content-preserving reductions

## The setup

Thread A established: any SAT → MCSP reduction must avoid naive truth-table
embedding. Where does the SAT-structure go? Let me try several structural
ideas.

## Idea B1: encode SAT clauses as "circuit fragments"

Each SAT clause `(x_i ∨ ¬x_j ∨ x_k)` is a 3-input OR gate (with one input
negated). The conjunction of clauses is an AND of these ORs. So φ has a
natural circuit C_φ of size O(m).

C_φ has *small* size (linear in m). So if we set T = truth table of C_φ
restricted to some inputs, T trivially has small circuit (= C_φ). That
doesn't distinguish SAT from unsat — both φ's give small circuits.

What we want: small-circuit iff *satisfiable*, large-circuit iff *unsat*.

C_φ being small doesn't depend on satisfiability. Useless.

## Idea B2: encode satisfiability as a structural feature

Consider the function:
  g_φ : {0,1}^n → {0,1}
  g_φ(x) = C_φ(x) = 1 iff x satisfies φ

g_φ is the SAT-checking function. Its truth table T = T(g_φ) has length 2^n.

Circuit complexity of g_φ:
- φ has a circuit of size O(m) computing g_φ (just evaluate the formula).
- So g_φ has size ≤ O(m).

This bound doesn't depend on satisfiability either! Whether φ ∈ SAT or not,
g_φ has a poly-size circuit.

**Insight**: the *circuit complexity* of g_φ is small regardless of φ's
satisfiability. SAT-status is about *whether g_φ has any 1's*, not about
*how complex g_φ is*.

So the connection between "satisfiable" and "small circuit complexity" is
indirect. We need to make satisfiability *structurally express itself* in
circuit complexity.

## Idea B3: differentiate via padding / hardness amplification

What if we set:
  T_φ = (truth table of g_φ) ⊕ (random-like noise)

If g_φ is the zero function (φ unsat), then T_φ = noise alone, which has
high circuit complexity ≈ 2^n / n.

If g_φ has some 1's (φ sat), then T_φ = g_φ ⊕ noise. Whether this has
small circuit depends on whether g_φ "cancels" the noise.

Issue: we need a *deterministic* construction of T_φ. We can't use real
noise; we need pseudorandom. But pseudorandom strings have *small* circuit
complexity by definition (the PRG itself). So T_φ = g_φ ⊕ PRG would still
have small circuit (= g_φ XOR PRG).

So even with PRG noise, T_φ has small circuit regardless of SAT status.

**Hmm.** The XOR-with-PRG trick doesn't break the symmetry.

## Idea B4: use *non-constructive* hardness

The set of high-circuit-complexity truth tables exists (by counting). Pick
a specific high-complexity T_0. If we could compute T_0 in poly time, we'd
have an explicit hard function — which would itself yield circuit lower
bounds, harder than what we're trying to prove.

So we can't *deterministically* fabricate a high-complexity T_0 in poly
time (without already solving an open problem).

**Insight**: deterministic poly-time reductions to MCSP face a chicken-and-
egg problem. The "no" instances need T to have *large* circuit complexity,
but we can't deterministically produce such T's without solving open
problems.

This is why Hirahara's reduction is *randomized*: random T has high circuit
complexity with high probability, but the same isn't poly-time computable.

## Idea B5: encode SAT *into the size parameter*

So far I've been varying T. What if we instead vary the size threshold s?

Given φ, set T to be a fixed canonical truth table, and let s depend on φ.

  s(φ) = some_function(φ) such that the MCSP instance (T, s(φ)) accepts
  iff φ is satisfiable.

But: T is fixed, so "T has circuit of size ≤ s" is monotone in s. So as
s increases, the answer transitions from "no" to "yes" at some threshold
s_0 = circuit complexity of T.

We'd need s(φ) to be ≥ s_0 iff φ ∈ SAT. But computing s_0 = circuit
complexity of T is itself MCSP-hard. We can't compute s_0 in poly time
without solving MCSP first.

**Insight**: varying s only doesn't work either — same chicken-and-egg
problem.

## Idea B6: combine varying T and s

T = f(φ), s = g(φ). We can vary both. The MCSP instance (T, s) is
accepted iff f(φ) has a circuit of size ≤ g(φ).

We need: f(φ) has a circuit of size ≤ g(φ) iff φ ∈ SAT.

Constraints:
- f must be poly-time computable from φ
- g must be poly-time computable
- f's output has length poly(|φ|) — so f produces "small" truth tables

A small truth table of length 2^k has k = O(log|φ|) input bits. Any
function on O(log|φ|) inputs has circuit complexity ≤ 2^{O(log|φ|)} / log =
poly(|φ|). So *any* such truth table can be computed by a poly-size
circuit. Setting g(φ) = some threshold:
- If g(φ) is "large enough," (T, s) is trivially yes.
- If g(φ) is "small enough," (T, s) is trivially no.
- Distinguishing requires picking g near the circuit complexity of f(φ),
  which we don't know.

Same chicken-and-egg.

## What's actually going on

The deep issue: MCSP captures *circuit complexity itself*. To reduce SAT
to MCSP, we'd need a poly-time map from SAT-instances to circuit-complexity-
questions. But satisfiability and circuit complexity are fundamentally
different *types* of information.

Hirahara's randomized reduction works because *random* inputs naturally
have high circuit complexity — randomness gives us the "no" instances
for free.

For deterministic reduction, we need an *explicit* function that's
provably high-complexity when φ is unsat and low-complexity when φ is sat.
Constructing such an explicit function is essentially equivalent to
solving circuit lower bound problems — which we don't know how to do.

## Honest verdict

Thread B confirms the deep obstruction: deterministic SAT → MCSP reductions
face a *chicken-and-egg* problem. We need to deterministically produce
high-circuit-complexity strings, which is itself a circuit-lower-bound
construction problem.

This is *why* Hirahara's recent breakthroughs are randomized — randomness
solves the chicken-and-egg for free (random strings are high-complexity
w.h.p.).

If I could deterministically construct high-complexity strings in poly
time, I'd already have explicit circuit lower bounds for *something* —
which is itself an open problem comparable to P ≠ NP in difficulty.

So: SAT NP-hardness of MCSP under deterministic poly-time reduction is
*at least as hard as* explicit circuit lower bound problems.

## Where this leaves me

Three threads have run:
- A: naive reduction fails on length blowup
- B: structural attempts hit chicken-and-egg obstruction

Both confirm: the problem really is open for a reason. The obstruction
is *structural*, not technical.

Let me try one more direction — Thread C — see if I can identify what
Hirahara's randomized reduction specifically exploits, and whether any
of it could be derandomized.
