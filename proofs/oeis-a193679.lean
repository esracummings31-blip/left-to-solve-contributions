import OMAStatements.S_oeis_a193679

namespace OMA.A193679
open Finset OMA.S_oeis_a193679

lemma minFac_pow {q k : ℕ} (hq : q.Prime) (hk : 0 < k) : (q ^ k).minFac = q := by
  have h1 : q ^ k ≠ 1 := by
    have := Nat.one_lt_pow hk.ne' hq.one_lt; omega
  have hm := Nat.minFac_prime h1
  exact (Nat.prime_dvd_prime_iff_eq hm hq).mp (hm.dvd_of_dvd_pow (Nat.minFac_dvd _))

lemma expM_ne (d : ℕ) : expMangoldt d ≠ 0 := by
  unfold expMangoldt; split_ifs with h
  · exact (Nat.minFac_pos d).ne'
  · omega

lemma expM_fact_le (n d q : ℕ) (hn : n ≠ 0) (hd : d ∣ n) :
    (expMangoldt d).factorization q ≤ n.factorization q := by
  unfold expMangoldt; split_ifs with h
  · exact (Nat.factorization_le_iff_dvd (Nat.minFac_pos d).ne' hn).mpr
      ((Nat.minFac_dvd d).trans hd) q
  · simp

lemma geom_sum (q e : ℕ) (hq : q.Prime) (he : 0 < e) :
    ∑ k ∈ Icc 1 e, Nat.totient (q ^ (e - k)) = q ^ (e - 1) := by
  have h1 : ∑ k ∈ Icc 1 e, Nat.totient (q ^ (e - k)) = ∑ j ∈ range (e - 1 + 1), Nat.totient (q ^ j) := by
    refine sum_nbij' (fun k => e - k) (fun j => e - j) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
    · intro j hj; simp only [mem_range] at hj; simp only [mem_Icc]; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro j hj; simp only [mem_range] at hj; omega
    · intro k _; rfl
  rw [h1, ← Nat.sum_divisors_prime_pow hq, Nat.sum_totient]

lemma key (n q : ℕ) (hn : n ≠ 0) (hq : q.Prime) (hqn : q ∣ n) :
    ∑ d ∈ n.divisors, Nat.totient (n / d) * (expMangoldt d).factorization q =
      Nat.totient n / (q - 1) := by
  set e := n.factorization q with he_def
  have he : 0 < e := (hq.dvd_iff_one_le_factorization hn).mp hqn
  set m := n / q ^ e with hm_def
  have hnm : q ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hcop : Nat.Coprime q m := Nat.coprime_ordCompl hq hn
  have hterm : ∀ d ∈ n.divisors, Nat.totient (n / d) * (expMangoldt d).factorization q =
      if IsPrimePow d ∧ d.minFac = q then Nat.totient (n / d) else 0 := by
    intro d _
    unfold expMangoldt
    by_cases h : IsPrimePow d
    · rw [if_pos h]
      have hp : d.minFac.Prime := Nat.minFac_prime h.ne_one
      rw [hp.factorization, Finsupp.single_apply]
      by_cases h2 : d.minFac = q
      · rw [if_pos h2, if_pos ⟨h, h2⟩, mul_one]
      · rw [if_neg h2, if_neg (fun h3 => h2 h3.2), mul_zero]
    · rw [if_neg h, if_neg (fun h3 => h h3.1)]; simp
  rw [sum_congr rfl hterm, ← sum_filter]
  have h2 : ∑ d ∈ n.divisors with IsPrimePow d ∧ d.minFac = q, Nat.totient (n / d) =
      ∑ k ∈ Icc 1 e, Nat.totient (n / q ^ k) := by
    symm
    refine sum_nbij' (fun k => q ^ k) (fun d => d.factorization q) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Icc] at hk
      simp only [mem_filter, Nat.mem_divisors]
      refine ⟨⟨(hq.pow_dvd_iff_le_factorization hn).mpr hk.2, hn⟩, ?_, minFac_pow hq (by omega)⟩
      exact (hq.isPrimePow).pow (by omega)
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, -⟩, hpp, hmin⟩ := hd
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      rw [minFac_pow hp hk] at hmin
      subst hmin
      simp only [mem_Icc, hp.factorization_pow, Finsupp.single_eq_same]
      exact ⟨hk, (hp.pow_dvd_iff_le_factorization hn).mp hdn⟩
    · intro k _
      simp [hq.factorization_pow]
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, -⟩, hpp, hmin⟩ := hd
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      rw [minFac_pow hp hk] at hmin
      subst hmin
      simp [hp.factorization_pow]
    · intro k _; rfl
  rw [h2]
  have h3 : ∀ k ∈ Icc 1 e, Nat.totient (n / q ^ k) = Nat.totient (q ^ (e - k)) * Nat.totient m := by
    intro k hk
    simp only [mem_Icc] at hk
    have : n / q ^ k = q ^ (e - k) * m := by
      rw [← hnm, show e = k + (e - k) by omega, pow_add, mul_assoc,
        Nat.mul_div_cancel_left _ (pow_pos hq.pos k)]
      congr 2; omega
    rw [this, Nat.totient_mul (Nat.Coprime.pow_left _ hcop)]
  rw [sum_congr rfl h3, ← sum_mul, geom_sum q e hq he]
  rw [← hnm, Nat.totient_mul (Nat.Coprime.pow_left _ hcop), Nat.totient_prime_pow hq he]
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  rw [show q ^ (e - 1) * (q - 1) * Nat.totient m = q ^ (e - 1) * Nat.totient m * (q - 1) by ring,
    Nat.mul_div_cancel _ hq1]

theorem sol : type_of% @OMA.S_oeis_a193679.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  unfold a
  have hL : ∀ p ∈ n.primeFactors, p ^ (Nat.totient n / (p - 1)) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hR : ∀ d ∈ n.divisors, expMangoldt d ^ Nat.totient (n / d) ≠ 0 := fun d _ =>
    pow_ne_zero _ (expM_ne d)
  apply Nat.eq_of_factorization_eq (prod_ne_zero_iff.mpr hL) (prod_ne_zero_iff.mpr hR)
  intro q
  rw [Nat.factorization_prod hL, Nat.factorization_prod hR]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul]
  by_cases h0 : n.factorization q = 0
  · rw [sum_eq_zero, sum_eq_zero]
    · intro d hd
      have := expM_fact_le n d q hn0 (Nat.dvd_of_mem_divisors hd)
      rw [h0] at this; simp; omega
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have : p.factorization q ≤ n.factorization q :=
        (Nat.factorization_le_iff_dvd hp'.ne_zero hn0).mpr (Nat.dvd_of_mem_primeFactors hp) q
      rw [h0] at this; simp; omega
  · have hqmem : q ∈ n.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h0
    have hq := Nat.prime_of_mem_primeFactors hqmem
    rw [key n q hn0 hq (Nat.dvd_of_mem_primeFactors hqmem), sum_eq_single q]
    · rw [hq.factorization, Finsupp.single_eq_same, mul_one]
    · intro p hp hpq
      rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply, if_neg hpq,
        mul_zero]
    · intro h; exact absurd hqmem h

end OMA.A193679

theorem OMA.solution : type_of% @OMA.S_oeis_a193679.main := OMA.A193679.sol
