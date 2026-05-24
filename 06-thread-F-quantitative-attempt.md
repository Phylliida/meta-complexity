# Thread F: A quantitative attack — try to prove ANY super-linear lower bound for SAT

**Reset**: instead of trying to leap to "SAT requires super-polynomial time," let me try the absolute minimal step:

**Goal**: prove SAT (on multi-tape Turing machines) requires time ω(n).

If even *this* is open, that tells us where we are. (It is.)

## What's known

- **Linear time**: SAT ∈ NTIME(n). Trivially.
- **Lower bound for SAT on RAM with O(log n) word**: SAT requires time × space ≥ n^{1.+something} (Fortnow, Lipton–Viglas, Williams). Williams (2008): SAT ∉ TIMESPACE(n^c, n^o(1)) for c ≈ 1.801.
- **Lower bound just on time**: essentially nothing. We do not know SAT requires time n log n on a multi-tape TM.

This is *embarrassing*. We can't even rule out that 3-SAT is solvable in linear time on a sufficiently clever model.

## A *concrete* attack on SAT ∉ TIME(n)

Suppose 3-SAT ∈ DTIME(n) on a multi-tape TM. Let M be a c·n time machine deciding 3-SAT.

Construct φ_M = "encode M and ask whether M, when run on input ⟨M, w⟩ (some self-referential encoding) accepts" — a SAT formula encoding the self-application.

If φ_M has poly description, then M decides φ_M in O(|φ_M|) time. But φ_M's truth value relates to M's own behavior...

This is just diagonalization again. Linear-time diagonalization gives DTIME(n) ⊊ DTIME(n log n), but doesn't separate SAT (a *specific* problem) from DTIME(n) — only it constructs *some* problem outside DTIME(n).

The reduction trick: SAT is NP-complete, so if any NP problem requires > n time, SAT does too (via the reduction). And by the nondeterministic time hierarchy, NTIME(n) ⊊ NTIME(n log n). So some problem in NTIME(n log n) \ NTIME(n) exists. If SAT can encode it... well, SAT can encode any NP problem via reduction. So SAT requires the time of the *hardest* problem at each level. Does this give us SAT ∉ DTIME(n)?

Argument attempt: by NTIME hierarchy, ∃ L ∈ NTIME(n log n) \ NTIME(n). Reduce L to SAT in time O(n log n) (Cook-Levin gives time O(p(n) log p(n))). The resulting SAT instance has size O(n log n). If SAT ∈ DTIME(n), then we can solve L in time O((n log n) · 1) = O(n log n), so L ∈ DTIME(n log n) ⊆ NTIME(n log n). That's not a contradiction — L is already known to be in NTIME(n log n).

I need to use SAT ∈ DTIME(n) to conclude L ∈ NTIME(n). But the reduction blows up to n log n, so the SAT instance has size n log n, and SAT takes O(n log n) time on it. That gives L ∈ DTIME(n log n), which is consistent with L ∉ NTIME(n).

**No contradiction.** The reduction blow-up swallows the gap.

To get a contradiction I'd need a *linear-size* reduction. Cook-Levin is O(p(n) log p(n)). Tighter reductions exist for specific problems but not generically.

**Verdict**: even SAT ∉ DTIME(n) is open. The "fine-grained" obstructions to NP separation start at the linear-time scale.

## What does this teach us?

The "scale" of our ignorance about P vs NP isn't just "we don't know about n^100 lower bounds." We don't even know about n^{1.001} lower bounds for SAT. The barrier is uniformly bad across all scales above linear.

This suggests P vs NP isn't a *quantitative* mystery (we're not "almost there, just need to push the exponent up") — it's a *qualitative* mystery (we're missing the technique entirely).

## My single best new observation from this session

If I had to nominate one thing I noticed that might be genuinely worth more thought (probably it isn't, but for the record):

**Observation**: The natural-proofs barrier requires a property that is constructive and large on *random* functions. But SAT viewed as a sequence of functions f_n: {0,1}^{poly(n)} → {0,1} is not a random function — it has *finite description complexity* (the SAT predicate has a fixed program). The natural-proofs barrier doesn't *strictly* require that the hardness property distinguish random from low-complexity — it requires that the property be large on random, *and* SAT possesses the property.

This means we might attack with a property that *fails* on random functions (so isn't natural) but holds on SAT-like-functions because of their *finite-description* structure. The property could be:

**"f has a finite (size-independent of n) description as a computable predicate over inputs of length n."**

This is true for SAT and false for random functions. It's a non-natural property (rare on random functions → not "large"). Could it be used for a lower bound?

The catch: every function in P/poly is computable, but its uniform description might have unbounded complexity (P/poly is non-uniform). However, every function in **P** has a finite uniform description (the polynomial-time TM). So this property *distinguishes P from non-uniform circuits*, not from non-uniform P/poly.

Hmm. But maybe that's useful: separating NP from **P** (not P/poly) might be more tractable than separating from P/poly. We "only" need: SAT has the property and *no problem in P does too*. But every problem in P has the property (it has a finite uniform description). So both SAT and every P problem have the property. Useless.

OK the observation doesn't pan out. But the *type* of observation — looking for non-natural properties that exploit uniformity — feels like the right zone.

This is the same zone Williams operated in for NEXP ⊄ ACC⁰. Scaling it down to P vs NP would be a Williams-flavored breakthrough.
