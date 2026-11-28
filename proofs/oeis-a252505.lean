import OMAStatements.S_oeis_a252505

namespace OMA.A252505
open Finset OMA.S_oeis_a252505

lemma m_ne (n : ℕ) : a058035 n ≠ 0 := by
  unfold a058035
  exact prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma m_fact (n p : ℕ) : (a058035 n).factorization p = min (n.factorization p) 3 := by
  unfold a058035
  rw [Nat.factorization_prod fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ n.primeFactors
  · rw [sum_eq_single p]
    · rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_eq_same, mul_one]
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, if_neg hqp,
        mul_zero]
    · intro h; exact absurd hp h
  · have h0 : n.factorization p = 0 := by
      rw [← Nat.support_factorization] at hp; exact Finsupp.notMem_support_iff.mp hp
    rw [h0, sum_eq_zero]
    · simp
    · intro q hq
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, if_neg hqp,
        mul_zero]

theorem sol : type_of% @OMA.S_oeis_a252505.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  unfold a
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  have hm0 := m_ne n
  constructor
  · rintro ⟨⟨hdn, -⟩, hfree⟩
    have hd0 : d ≠ 0 := by rintro rfl; simp at hdn; exact hn0 hdn
    refine ⟨(Nat.factorization_le_iff_dvd hd0 hm0).mp ?_, hm0⟩
    intro p
    rw [m_fact]
    have h1 : d.factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd hd0 hn0).mpr hdn p
    by_cases hp : p ∈ d.primeFactors
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have h2 : ¬ 4 ≤ d.factorization p := fun h =>
        hfree p hp ((hpp.pow_dvd_iff_le_factorization hd0).mpr h)
      omega
    · have h0 : d.factorization p = 0 := by
        rw [← Nat.support_factorization] at hp; exact Finsupp.notMem_support_iff.mp hp
      omega
  · rintro ⟨hdm, -⟩
    have hd0 : d ≠ 0 := by rintro rfl; simp at hdm; exact hm0 hdm
    have hle := (Nat.factorization_le_iff_dvd hd0 hm0).mpr hdm
    refine ⟨⟨(Nat.factorization_le_iff_dvd hd0 hn0).mp ?_, hn0⟩, ?_⟩
    · intro p
      have := hle p; rw [m_fact] at this; omega
    · intro p hp h4
      have hpp := Nat.prime_of_mem_primeFactors hp
      have h := (hpp.pow_dvd_iff_le_factorization hd0).mp h4
      have := hle p; rw [m_fact] at this; omega

end OMA.A252505

theorem OMA.solution : type_of% @OMA.S_oeis_a252505.main := OMA.A252505.sol
