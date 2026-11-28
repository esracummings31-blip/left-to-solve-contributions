import OMAStatements.S_oeis_a084091

namespace OMA.A084091
open Finset PowerSeries

def chi (d : ℕ) : ℚ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0

lemma mod3 (a : ℕ) : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega

lemma prod_eq : (1 + X + X ^ 2 : PowerSeries ℚ) * PowerSeries.mk chi = X := by
  ext m
  rw [add_mul, add_mul, one_mul, pow_two, mul_assoc]
  simp only [map_add]
  rcases m with _ | _ | m
  · simp [chi]
  · simp [coeff_succ_X_mul, chi]
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_X]
    simp only [coeff_mk, chi]
    split_ifs <;> (try norm_num) <;> omega

lemma G_eq : X * (1 + X + X ^ 2 : PowerSeries ℚ)⁻¹ = PowerSeries.mk chi := by
  have hc : constantCoeff (1 + X + X ^ 2 : PowerSeries ℚ) ≠ 0 := by simp
  calc X * (1 + X + X ^ 2 : PowerSeries ℚ)⁻¹
      = ((1 + X + X ^ 2) * PowerSeries.mk chi) * (1 + X + X ^ 2 : PowerSeries ℚ)⁻¹ := by
        rw [prod_eq]
    _ = PowerSeries.mk chi * ((1 + X + X ^ 2) * (1 + X + X ^ 2 : PowerSeries ℚ)⁻¹) := by ring
    _ = PowerSeries.mk chi := by rw [PowerSeries.mul_inv_cancel _ hc, mul_one]

theorem sol : type_of% @OMA.S_oeis_a084091.main := by
  intro n hn
  rw [G_eq]
  simp only [coeff_mk]
  change _ = ∑ d ∈ n.divisors, (if (n / d).primeFactors ⊆ {2} then chi d else 0)
  rw [← Nat.sum_div_divisors n (fun d => if (n / d).primeFactors ⊆ {2} then chi d else 0)]
  have hdd : ∀ d ∈ n.divisors, (if (n / (n / d)).primeFactors ⊆ {2} then chi (n / d) else 0) =
      if d.primeFactors ⊆ {2} then chi (n / d) else 0 := by
    intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)]
  rw [sum_congr rfl hdd, ← sum_filter, ← sum_filter]
  refine sum_nbij' (fun k => 2 ^ k) (fun e => e.factorization 2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨hk.2, by omega⟩, ?_⟩
    intro p hp
    have := (Nat.mem_primeFactors.mp hp)
    have h2 : p ∣ 2 := this.1.dvd_of_dvd_pow this.2.1
    rw [mem_singleton]
    exact (Nat.prime_dvd_prime_iff_eq this.1 Nat.prime_two).mp h2
  · intro e he
    simp only [mem_filter, Nat.mem_divisors] at he
    simp only [mem_filter, mem_range]
    have he0 : e ≠ 0 := by rintro rfl; simp at he
    have hpow : 2 ^ e.factorization 2 ∣ e := Nat.ordProj_dvd e 2
    refine ⟨?_, hpow.trans he.1.1⟩
    have h1 : 2 ^ e.factorization 2 ≤ n := Nat.le_of_dvd (by omega) (hpow.trans he.1.1)
    have h2 : e.factorization 2 < 2 ^ e.factorization 2 := Nat.lt_two_pow_self
    omega
  · intro k _
    simp [Nat.Prime.factorization_self Nat.prime_two]
  · intro e he
    simp only [mem_filter, Nat.mem_divisors] at he
    have he0 : e ≠ 0 := by rintro rfl; simp at he
    symm
    apply Nat.eq_pow_of_factorization_eq_single he0
    ext q
    by_cases hq : q = 2
    · subst hq; simp
    · rw [Finsupp.single_apply, if_neg (Ne.symm hq)]
      by_contra hne
      have : q ∈ e.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      exact hq (mem_singleton.mp (he.2 this))
  · intro k _
    rfl

end OMA.A084091

theorem OMA.solution : type_of% @OMA.S_oeis_a084091.main := OMA.A084091.sol
