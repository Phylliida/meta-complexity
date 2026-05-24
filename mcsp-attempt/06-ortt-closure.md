# Sharpening: MCSP and OR-tt closure

## The key structural observation

For any NP-complete language L:
- **m-1 reductions to L**: x → single y, x ∈ L' iff y ∈ L
- **OR-tt reductions to L**: x → list (y_1, ..., y_K), x ∈ L' iff ∃i: y_i ∈ L

Trivially m-1 ⊆ OR-tt. The interesting question: is L's "OR-tt-closure"
equal to its "m-1-closure"?

For SAT: **YES**. Given K SAT instances φ_1, ..., φ_K, the combined
formula φ_combined := φ_1 ∨ φ_2 ∨ ... ∨ φ_K (over disjoint variable sets)
satisfies: φ_combined ∈ SAT iff ∃ i: φ_i ∈ SAT.

Construction: introduce K "selector" variables s_1, ..., s_K with
constraint "exactly one s_i = 1" (encoded as poly-size clauses). Combine
φ_combined := (s_1 → φ_1) ∧ (s_2 → φ_2) ∧ ... ∧ (s_K → φ_K) ∧
(exactly-one). This is a single SAT instance, size O(K · max(|φ_i|)).

So SAT's m-1-closure = OR-tt-closure. This is why OR-tt-reducibility
*to* SAT collapses to many-one reducibility *to* SAT.

For MCSP: **CONJECTURED NO**. The natural combining of truth tables
gives joint-CC, not min-CC. There's no obvious construction that turns
"∃ i: (T_i, s_i) ∈ MCSP" into a single (T_combined, s_combined) ∈ MCSP
relation.

## Why this matters

If MCSP's m-1-closure ⊊ OR-tt-closure (strictly), then:
- Hirahara's randomized reduction (which is morally OR-tt over random
  seeds) gives **OR-tt NP-hardness** of MCSP.
- But this does NOT lift to **m-1 NP-hardness** of MCSP, because OR-tt
  reduction doesn't collapse to m-1 for MCSP.

In short: **Hirahara's result might be the strongest possible** —
m-1 NP-hardness of MCSP might be genuinely impossible (not just unknown).

## The precise conjecture

**Conjecture (Joint-vs-Min Barrier)**:

> There is no polynomial-time function F : ({0,1}^N × ℕ)^K → {0,1}^M × ℕ
> (where M, K are poly(N)) such that for all sequences of MCSP instances
> (T_1, s_1), ..., (T_K, s_K):
>
>   F((T_1, s_1), ..., (T_K, s_K)) ∈ MCSP iff ∃ i: (T_i, s_i) ∈ MCSP.

If this conjecture holds, MCSP is provably NOT closed under OR-tt
reductions in polynomial time. This would explain (formally) why
Hirahara's randomized OR-tt doesn't derandomize to many-one.

## Why I believe the conjecture

**Information-theoretic intuition**: an MCSP instance (T, s) encodes
information about T (length N) and threshold s (length log N). The
"answer bit" of MCSP(T, s) depends on CircuitSize(T), a specific
function of T.

If F combines K instances into one, then F's output (T_combined, s_combined)
has total information O(M + log M) ≈ O(M).

For F to correctly compute "∃ i: (T_i, s_i) ∈ MCSP," F's output must
*reflect* the answer bits of all K candidates. There are 2^K possible
combinations of answer bits, requiring log(2^K) = K bits to distinguish.

If M = poly(N), then F has poly(N) output bits. For K = poly(N), F's
output has enough room to encode all answer bits — so information-
theoretically, there's no obstruction.

So information theory doesn't directly forbid F. The obstruction must
be *computational*: F must compute the answer bits efficiently from input,
which is itself MCSP-hard (recursively).

This makes the conjecture *self-referential* and harder to prove. But it's
also why this is plausibly a real barrier.

## A weaker (provable?) version

**Weak Conjecture**: For any poly-time F with the above signature, there
exist (T_1, s_1), ..., (T_K, s_K) such that F's answer is incorrect.

This is "F fails on some adversarial input." Provable if I can construct
adversarial inputs.

**Adversarial construction attempt**: pick T_1 = constant 0 (trivially
small circuit), T_2 = some hard truth table. Set s_1 = 1 (so (T_1, 1)
∈ MCSP because constant has size 1). Set s_2 = small (so (T_2, s_2)
∉ MCSP since T_2 is hard).

Then ∃ i: (T_i, s_i) ∈ MCSP (because of i=1). So F should output
(T_combined, s_combined) ∈ MCSP.

F is deterministic. F's output depends on (T_1, s_1, T_2, s_2). It must
produce something with small circuit (≤ s_combined).

Now flip the example: T_1 = same constant 0 with s_1 = 0 (so (T_1, 0)
∉ MCSP, since circuit size ≥ 1). T_2 same as above with s_2 small (still
∉ MCSP).

Then no i has (T_i, s_i) ∈ MCSP. So F should output (T_combined, s_combined)
∉ MCSP.

The two cases differ only in s_1 (0 vs 1). F must give different answer
for these two cases. F's output (T_combined, s_combined) is poly-time
computable from inputs, so it can certainly depend on s_1.

But here's the rub: in case 1, (T_combined, s_combined) ∈ MCSP means
CircuitSize(T_combined) ≤ s_combined. In case 2, ∉ means strict.

For F to "switch" based on s_1: F can output a circuit-complexity-
threshold that depends on s_1.

OK so the adversarial argument doesn't immediately kill F. F has freedom
to engineer T_combined based on inputs.

Let me try harder. Adversarial construction: pick T_1 and T_2 such that
distinguishing "T_1 has small circuit" from "T_2 has small circuit"
requires solving MCSP itself.

Hmm, but F doesn't need to solve MCSP — F just needs to *output* an
MCSP instance whose answer matches the OR of input answers. F can use
the structure of inputs to encode the answer.

Specifically: F could output T_combined := "0^N if all (T_i, s_i) are
no, 1^N otherwise" — that is, F internally computes the OR and outputs
a fixed yes/no instance based on the result.

Wait, but F is supposed to be poly-time, and computing whether
(T_i, s_i) ∈ MCSP IS MCSP itself. So F can't internally solve MCSP.

This is the key: F is poly-time, so F cannot compute the answer to MCSP
on its inputs. F must produce an output whose CircuitSize-relation to
s_combined matches the OR of inputs, WITHOUT computing the OR.

This is the actual obstruction. F doesn't know the answers, so F can't
"just engineer" the output.

## Sharpening the argument

Suppose F is poly-time and works for all inputs. Consider the function:

  g(T_1, s_1, ..., T_K, s_K) := MCSP(T_combined, s_combined)
                              = MCSP(F((T_1, s_1), ..., (T_K, s_K)))

By assumption, g = ∃ i: MCSP(T_i, s_i).

So g is poly-time computable (compute F, then MCSP on result). But ∃ i:
MCSP(T_i, s_i) is a K-instance MCSP problem.

If g were poly-time computable, then deciding ∃ i: MCSP(T_i, s_i) is
poly-time-equivalent to deciding single MCSP. But ∃ i: MCSP is
**at least as hard** as single MCSP (set K=1).

Hmm, no contradiction yet. The "if MCSP ∈ P then OR-MCSP ∈ P" direction
is trivial (just run MCSP K times).

The interesting direction: if there's a poly-time F computing OR-MCSP via
single MCSP (with combining), then... OR-MCSP many-one-reduces to MCSP.
That's the conjecture.

We don't have an immediate contradiction. The conjecture remains open.

But: this DOES give a conditional version. **If MCSP ∈ P, then so is
OR-MCSP, and the question is moot.** **If MCSP ∉ P, then the existence
of F implies OR-MCSP many-one reduces to MCSP, which doesn't have a
known direct obstruction but is conjectured false.**

## Where I am

I've sharpened the joint-vs-min observation into a clean conjecture about
OR-tt closure of MCSP. I've identified:
- The conjecture is plausible because of the structural difference between
  SAT (closed under OR-tt) and MCSP (apparently not).
- The conjecture is not immediately provable — the information-theoretic
  argument fails (enough bits available).
- The obstruction is *computational*: F is poly-time, so it can't solve
  MCSP itself.
- A *weaker* version (F fails on some input) requires constructing
  adversarial inputs, which I attempted but didn't kill F yet.

This is the right *framing* of a potential new barrier. Proving it
rigorously is research-grade.

## What's actually in the literature

This is well-trodden ground. The relevant concept is **"reducibility
closure"**:
- Hirahara-Santhanam 2017: study MCSP's closure under various reductions
- Allender 2021 surveys: closure properties of MCSP, MKtP
- Specific result: MCSP is "almost everywhere" hard for OR-tt reductions
  under certain hypotheses

I haven't seen "MCSP is provably not OR-tt-many-one collapsible" as a
clean theorem, but it's adjacent to known results.

My contribution: framing this as a *barrier* candidate (joint-vs-min)
that's specifically about combining many-one reductions.

## Promoting to a Lean formalization

The conjecture is clean enough to state in Lean:

```
conjecture or_tt_not_closed_under_many_one :
  ¬ ∃ F : (TruthTable × Nat) → (TruthTable × Nat) → (TruthTable × Nat),
    PolyTime F ∧
    ∀ (T1 T2 : TruthTable) (s1 s2 : Nat),
      MCSP (F (T1, s1) (T2, s2)) ↔ MCSP (T1, s1) ∨ MCSP (T2, s2)
```

(Stated as an axiom or conjecture; not a theorem we can prove.)

Let me add this as B14 in Lean.
