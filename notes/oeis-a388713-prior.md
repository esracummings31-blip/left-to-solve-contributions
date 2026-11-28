# Choosable initial intervals family (A238873, A387118, A388711, A388712, A388713) — prior attempts
- No PRs for any of the five (gh search 28 Nov 2026), no desk notes, liveAgents 0, all unformalized.
- Sibling A387112 (prime-index version) has two open PRs by others (#16879, #20948); not touched.
- Literature: Clément Garrot (OEIS A387112, Aug 31 2026) gave the pigeonhole/greedy proof that
  intervals {1..y_i} (sorted increasingly) have distinct representatives iff y(i) >= i, and noted it
  also settles A238873, A387118, A388711. So these are FORMALIZATIONS of a known argument, not new.
- Proof: one shared core lemma (Choosable sorted-desc list <-> reversed list superdiagonal) +
  Nat.card_congr per problem. Simulated check.sh accepted, standard axioms.
