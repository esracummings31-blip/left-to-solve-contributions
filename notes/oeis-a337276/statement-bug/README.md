# NOT a refutation of the A337276 conjecture

`disproof_of_buggy_statement.lean` is a kernel-checked proof that the Lean statement merged upstream
(`statements/oeis-a337276.lean`, as of 2026-12-01) is false. It is false only because of a translation
bug: the set in `next` has no `0 < m`, so `next [2,1] = 0` and the sequence collapses to 0s.
It says nothing about the real conjecture (every 2·odd appears in A336957). It was **not submitted**
and must not be submitted as a result. The corrected statement is `../statement_fixed.lean`
(open upstream PR #123765 by K0-3A also has `0 < m`).
