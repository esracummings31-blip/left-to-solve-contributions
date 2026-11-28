# oeis-a114976 — prior attempts
- No PRs (gh search), no desk notes, liveAgents 0; category unformalized (no Lean statement existed).
- OEIS only records the two observations (a(n)=2 iff n prime; a(n) odd iff n square, "at least for the
  very first terms") with no proof; no formula given.
- Proof found (new as far as I can tell, easy): toggling the element m preserves "mean = m", so the
  number N(m) of subsets with mean m is odd; hence a(n) == tau(n) (mod 2). For primes only {1} and {p}.
- Proof: proofs/oeis-a114976.lean (t.lean here), simulated check.sh: accepted, standard axioms.
