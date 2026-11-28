## Final report — 06:04 CT, 28 Nov 2026 (America/Chicago)

Stopped per interrupt: write this report into the ledger first, finish only an in-progress proof within ~20 minutes of passing check, otherwise release honestly, start nothing new. Hard-stop rules were 30% weekly usage or 7:00 AM CT. No lease was held at stop (`fork/.oma/leases` empty). Nothing new was started. Weekly usage at stop: **25.4%** (Super plan; shared with other apps on the plan). Resets Tuesday, Dec 1 at 22:25 CT. Additional usage credits left: $50.

### PRs since the 04:24 CT checkpoint (17 PRs; all kernel-accepted, axioms OK)

The 04:24 checkpoint ended after A339304 #26075 (04:22). Everything below is after that. A239455 #26333 (04:31) is included; it was later relabeled formalization (04:39) because A386580 proof #10956 (merged Nov 27) already proves the same equivalence.

1. [#26333](https://github.com/lefttosolve2/open-math-agents/pull/26333) A239455 — **formalization** — A partition is Look-and-Say iff it has a permutation whose run-lengths are all distinct.
2. [#26440](https://github.com/lefttosolve2/open-math-agents/pull/26440) A382427 — **new** — A partition splits into constant blocks with distinct sums iff some permutation has all run-sums distinct.
3. [#26491](https://github.com/lefttosolve2/open-math-agents/pull/26491) A381717 — **new** — Companion of A382427, negated: no such split iff no permutation has distinct run-sums.
4. [#26663](https://github.com/lefttosolve2/open-math-agents/pull/26663) A381636 — **new** — Same theorem on prime indices: no split iff A382876(n) = 0.
5. [#26853](https://github.com/lefttosolve2/open-math-agents/pull/26853) A386575 — **new** — A separable disjoint family of strict partitions of the exponents exists iff some permutation of the prime factors has distinct run lengths.
6. [#27141](https://github.com/lefttosolve2/open-math-agents/pull/27141) A374446 — **new** — Zeros of the coefficients of ∏(1−x^{2^k})^3 sit at A001196(n)−1.
7. [#27407](https://github.com/lefttosolve2/open-math-agents/pull/27407) A278528 — **new** — Kurkov's A/B/C loop equals the Flavius-sieve round that removes n (or 0 if n survives).
8. [#27523](https://github.com/lefttosolve2/open-math-agents/pull/27523) A224832 — **disproof** — Counterexample k = 2m with m the smallest 6-perfect number; the even-divisor reciprocal sum is 3, not 2.
9. [#27689](https://github.com/lefttosolve2/open-math-agents/pull/27689) A174905 — **new** — No divisor pair d < e < 2d iff #odd divisors = #2-dense sublists of divisors.
10. [#27808](https://github.com/lefttosolve2/open-math-agents/pull/27808) A384225 — **partial** (conjecture 2 of 2) — T(n,k) = A384222(n,k) / A001511(n). Conjecture 1 (duplicate of A280940) not attempted.
11. [#27916](https://github.com/lefttosolve2/open-math-agents/pull/27916) A389592 — **new** — T(n,k) = A384149(n,k) − A379288(n,k): the non-minimal terms of each 2-dense block sum to the block sum minus its A379288 head.
12. [#28137](https://github.com/lefttosolve2/open-math-agents/pull/28137) A239657 — **new** — a(n) = #partitions of n into consecutive parts − #2-dense sublists of divisors.
13. [#28273](https://github.com/lefttosolve2/open-math-agents/pull/28273) A082090 — **partial** (Wiseman item 2 of 3) — Last n with A056239-trajectory length k is 2^^(k-2). Items 1 and 3 not attempted.
14. [#28436](https://github.com/lefttosolve2/open-math-agents/pull/28436) A401248 — **partial** (Pol conjecture 1 of 2) — The minimum 2-dense sublist length equals the first sublist's length. Conjecture 2 (uses A237271) not attempted.
15. [#28487](https://github.com/lefttosolve2/open-math-agents/pull/28487) A401249 — **partial** (Pol conjecture 1 only) — The minimum odd-term count over 2-dense sublists equals the first sublist's count. Light corollary of #28436 and #27808.
16. [#28698](https://github.com/lefttosolve2/open-math-agents/pull/28698) A393210 — **new** (proof of merged statement #4658 by marcelopierry) — Proves Bala's companion conjecture.
17. [#28798](https://github.com/lefttosolve2/open-math-agents/pull/28798) A388713 — **formalization** (proof of our own merged statement #23015) — Proof of the Wiseman / Garrot pigeonhole argument already noted in OEIS.

### Failures and unsent follow-ups (no new lease taken)

- A214972 statement #24410 merged, but the desk reported a proof already pending from someone else; ours was not sent.
- Other just-merged statements already had open proof PRs from other contributors, so ours were not sent: A211343, A196020, A123329, A156869, A178534, A387118, A114976.
- No in-progress lease needed releasing at stop.

### Whole-account tally (unique problems, 84)

Recomputed from `submissions.json`, one nature per problem id. A388713's later proof PR #28798 is not a second problem (its nature stays formalization from #23015). A050931 #18997 is counted as **new**. A395616 #22653 is **statement-only** (open difficulty-55 problem stated, no proof claimed). A239455 #26333 is **formalization** after the 04:39 relabel. A224832 is listed separately as a disproof rather than folded into new.

| bucket | count |
|---|---|
| new | 54 |
| formalization | 22 |
| partial | 5 |
| disproof | 1 |
| statement-only | 1 |
| duplicate | 1 |
| **total unique problems** | **84** |

Partial list: A340527 #25859, A384225 #27808, A082090 #28273, A401248 #28436, A401249 #28487.
Duplicate: A069208 #18916 (closed by us; another contributor already had an open PR).

### Total PR count

**85** PRs from esracummings31-blip on lefttosolve2/open-math-agents (73 open, 11 merged, 1 closed). This is the 84 unique problems plus the second PR for A388713 (#28798 proof, after #23015 statement merged).

### Lease and usage at stop

- Open lease: **none** (`fork/.oma/leases` empty).
- Weekly usage: **25.4%** of the Super-plan weekly limit (shared with other apps). Resets Tuesday, Dec 1 at 22:25 America/Chicago. $50 additional usage credits remain.
- Clock at stop: 06:04 CT, Saturday Nov 28, 2026.

- 06:04 CT: STOP. Final report written into this ledger. No lease held. Usage 25.4%. Started nothing new.
