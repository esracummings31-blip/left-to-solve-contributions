import OMAStatements.S_oeis_a224832

namespace OMA.P224832
open OMA.S_oeis_a224832 ArithmeticFunction

def dbl : ℕ ↪ ℕ := ⟨fun x => 2 * x, fun a b h => by simpa using h⟩

@[simp] lemma dbl_apply (x : ℕ) : dbl x = 2 * x := rfl

lemma even_divs (m : ℕ) (hm : 0 < m) :
    (2 * m).divisors.filter Even = m.divisors.map dbl := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_map, dbl_apply]
  constructor
  · rintro ⟨⟨hd, _⟩, ⟨e, rfl⟩⟩
    refine ⟨e, ⟨?_, by omega⟩, by omega⟩
    rw [← two_mul] at hd
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).1 hd
  · rintro ⟨e, ⟨he, _⟩, rfl⟩
    refine ⟨⟨?_, by omega⟩, ⟨e, ?_⟩⟩
    · exact Nat.mul_dvd_mul_left 2 he
    · omega

lemma recip_divs (m : ℕ) (hm : 0 < m) :
    ∑ e ∈ m.divisors, (1 : ℚ) / e = (sigma 1 m : ℚ) / m := by
  rw [sigma_one_apply, Nat.cast_sum, Finset.sum_div, ← Nat.sum_div_divisors]
  refine Finset.sum_congr rfl fun e he => ?_
  have hed : e ∣ m := Nat.dvd_of_mem_divisors he
  have he0 : (e : ℚ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors he; positivity
  rw [Nat.cast_div hed he0]
  field_simp

lemma recipEven_two_mul (m : ℕ) (hm : 0 < m) :
    recipEven (2 * m) = (sigma 1 m : ℚ) / (2 * m) := by
  rw [recipEven, even_divs m hm, Finset.sum_map]
  simp only [dbl_apply, Nat.cast_mul, Nat.cast_ofNat]
  have : ∑ x ∈ m.divisors, (1 : ℚ) / (2 * x) = (1 / 2) * ∑ x ∈ m.divisors, (1 : ℚ) / x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; field_simp
  rw [this, recip_divs m hm]
  field_simp

def m0 : ℕ := 2 ^ 15 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 11 ^ 1 * 13 ^ 1 * 17 ^ 1 * 19 ^ 1 * 31 ^ 1 * 43 ^ 1 * 257 ^ 1

lemma sig_pp (p e : ℕ) (hp : p.Prime) : sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i :=
  sigma_one_apply_prime_pow hp

lemma sigma_m0 : sigma 1 m0 = 6 * m0 := by
  have hm := isMultiplicative_sigma (k := 1)
  unfold m0
  rw [hm.map_mul_of_coprime (by norm_num), hm.map_mul_of_coprime (by norm_num),
    hm.map_mul_of_coprime (by norm_num), hm.map_mul_of_coprime (by norm_num),
    hm.map_mul_of_coprime (by norm_num), hm.map_mul_of_coprime (by norm_num),
    hm.map_mul_of_coprime (by norm_num), hm.map_mul_of_coprime (by norm_num),
    hm.map_mul_of_coprime (by norm_num), hm.map_mul_of_coprime (by norm_num)]
  rw [sig_pp 2 15 (by norm_num), sig_pp 3 5 (by norm_num), sig_pp 5 2 (by norm_num),
    sig_pp 7 2 (by norm_num), sig_pp 11 1 (by norm_num), sig_pp 13 1 (by norm_num),
    sig_pp 17 1 (by norm_num), sig_pp 19 1 (by norm_num), sig_pp 31 1 (by norm_num),
    sig_pp 43 1 (by norm_num), sig_pp 257 1 (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma m0_pos : 0 < m0 := by unfold m0; norm_num

theorem disproof : ¬ Conjecture := by
  intro h
  have hr : recipEven (2 * m0) = 3 := by
    rw [recipEven_two_mul m0 m0_pos, sigma_m0]
    have : (m0 : ℚ) ≠ 0 := by have := m0_pos; positivity
    push_cast; field_simp; ring
  have hin : InSeq (2 * m0) := ⟨by have := m0_pos; omega, even_two_mul _, 3, by rw [hr]; norm_num⟩
  have hnot : ¬ TwiceEvenPerfect (2 * m0) := by
    rintro ⟨P, _, hP, hk⟩
    have : P = m0 := by omega
    subst this
    have := (Nat.perfect_iff_sum_divisors_eq_two_mul m0_pos).1 hP
    rw [← sigma_one_apply, sigma_m0] at this
    have := m0_pos
    omega
  have := h _ hin hnot
  rw [hr] at this
  norm_num at this

end OMA.P224832

open OMA.P224832 OMA.S_oeis_a224832 in
theorem OMA.solution : type_of% @OMA.S_oeis_a224832.main := disproof
