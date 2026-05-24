# Barrier search, push 2: Information-vs-Computation Gap

## The idea

Information theory measures *how many bits* of information are needed to solve a problem. Computation theory measures *operations*. The gap between them is fundamental.

A famous instance: one-time pads are information-theoretically secure (Shannon, 1949) but inefficient. Public-key crypto is information-theoretically insecure but computationally secure (Goldwasser-Micali, 1982).

**Hypothesis**: any proof technique that argues purely from information-theoretic quantities — entropy, mutual information, channel capacity — cannot separate P from NP.

Why? Because P and NP can be made to have *identical* information-theoretic structure on the same problems. The difference between them is computational, not informational.

## First attempt at formalizing

**Definition (information-theoretic technique)**: A proof technique T is *information-theoretic* if its argument depends only on entropy/mutual-information quantities of input/output distributions and intermediate states, treating operations as costless.

**Theorem candidate**: An information-theoretic technique cannot prove P ≠ NP.

*Sketch*: Both P and NP problems can have outputs that depend on every bit of input (so H(output | input) = 0 in both classes), and witnesses for NP can be information-theoretically "easy to find" (low conditional entropy) without being computationally easy to find. The information-theoretic distinction collapses.

*Strong evidence*: cryptographic hash functions like SHA-256 produce outputs whose conditional entropy on inputs is full (each output is essentially a "random" function of input) but are computable in polynomial time. So a function f ∈ P can be information-theoretically indistinguishable from a random function. A purely information-theoretic argument can't tell f apart from random — but SAT isn't a random function, so an info-theoretic argument can't tell SAT apart from a hash either.

## But wait — is this really a barrier?

Let me check rigor. The claim is: information-theoretic techniques can't separate P from NP. What does "information-theoretic technique" mean precisely?

**Sharper definition attempt**: a technique is information-theoretic if it can be formulated within Shannon information theory using only:
- Entropy H(X)
- Conditional entropy H(X | Y)  
- Mutual information I(X; Y)
- Channel capacity
- Rate-distortion functions
- No reference to computation time, space, or circuit complexity

By this definition, info-theoretic techniques work on *abstract distributions*. They don't see computational structure.

**Now the barrier**: P and NP are *computational* classes — defined by resource bounds on operations. An info-theoretic technique that ignores operations cannot distinguish them, because the same information-theoretic input/output behavior is achievable by both.

This is *almost* a barrier, but it's also tautological — by definition, info-theoretic techniques ignore computation, so they can't argue about computational classes.

## Is this barrier known?

Yes — this is folklore in the cryptography / complexity boundary. The whole reason "computational complexity" exists as a separate field from "information theory" is this gap.

Specifically:
- **Yao's principle**: distinguishability in poly-time vs information-theoretic distinguishability
- **Pseudorandomness theory**: PRGs *exploit* this gap — they produce computationally-random but information-theoretically-deterministic sequences
- **Levin's universal one-way functions**: based on this gap

So this isn't a "new" barrier in the field. But it might be new-to-me in formal articulation.

## Can I sharpen this to make it a genuinely new statement?

Let me try. What if the barrier is about **statistical inference techniques** vs computational separation?

**Hypothesis**: Any proof technique based on statistical inference (likelihood ratios, hypothesis testing, Bayesian reasoning over distributions) cannot prove P ≠ NP.

*Counterexample candidate*: Razborov-Rudich naturalness is about distributions of functions and uses statistical structure (random vs structured functions). But naturalness is itself a barrier — meaning, the technique that R-R prove cannot work *is* statistical inference applied to function distributions.

So R-R proves: statistical techniques are too coarse to separate NP from P/poly. This is essentially the info-theoretic barrier in disguise.

OK so my "new" barrier candidate is essentially Razborov-Rudich naturalness reformulated.

## Pushing harder: what info-theoretic quantity *might* work?

If pure info-theoretic techniques can't work, what about *time-bounded* info-theoretic techniques?

**Time-bounded Kolmogorov complexity** is computational-information hybrid. Levin's Kt, polynomial-time-bounded K, etc. These quantities depend on computation.

Hirahara's work on MKtP exploits time-bounded K. This is a *non-information-theoretic* technique in my sense — it uses computation bounds.

So the natural conclusion: separations must use *time-bounded* (or *resource-bounded*) information quantities, not pure information-theoretic ones.

This is consistent with the algorithmic-method tradition (Williams) and the meta-complexity tradition (Hirahara).

## Verdict for push 2

I articulated an info-theoretic barrier, but it's essentially folklore / equivalent to Razborov-Rudich naturalness in disguise. Not a new barrier.

But: pushing this revealed a *positive* direction — meta-complexity (resource-bounded K, MKtP) is the natural extension of info-theoretic techniques into the computational realm. This is where the "right" technique might live.

Still, I have not found a genuinely new barrier. Continuing.
