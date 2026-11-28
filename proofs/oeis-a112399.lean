import OMAStatements.S_oeis_a112399

namespace OMA.S_oeis_a112399.Pf
open OMA.S_oeis_a112399 Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

lemma swap (H : ℕ → ℕ → ℤ) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), H d m =
      ∑ j ∈ Ioc 0 N, ∑ x ∈ j.divisorsAntidiagonal, H x.1 x.2 := by
  set P := (Ioc 0 N ×ˢ Ioc 0 N).filter (fun x : ℕ × ℕ => x.1 * x.2 ≤ N) with hP
  have h1 : ∑ x ∈ P, H x.1 x.2 = ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), H d m := by
    apply sum_finset_product
    rintro ⟨d, m⟩
    simp only [hP, mem_filter, mem_product, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨⟨h1, h2⟩, h3, (Nat.le_div_iff_mul_le h1).2 (by nlinarith)⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h5 := (Nat.le_div_iff_mul_le h1).1 h4
      refine ⟨⟨⟨h1, h2⟩, h3, by nlinarith⟩, by nlinarith⟩
  rw [← h1, ← sum_fiberwise_of_maps_to (s := P) (t := Ioc 0 N) (g := fun x => x.1 * x.2)]
  · apply sum_congr rfl
    intro j hj
    apply sum_congr _ (fun _ _ => rfl)
    ext ⟨d, m⟩
    simp only [hP, mem_filter, mem_product, mem_Ioc, Nat.mem_divisorsAntidiagonal] at hj ⊢
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      subst h
      have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hj)
      have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hj)
      refine ⟨⟨⟨⟨hd, ?_⟩, hm, ?_⟩, hj.2⟩, rfl⟩ <;> nlinarith
  · intro x hx
    simp only [hP, mem_filter, mem_product, mem_Ioc] at hx ⊢
    exact ⟨Nat.mul_pos hx.1.1.1 hx.1.2.1, hx.2⟩

lemma sum_moebius_divisors (k : ℕ) : ∑ d ∈ k.divisors, μ d = if k = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f k) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at this
  exact this

lemma a_eq (n : ℕ) : a n = ∑ j ∈ Ioc 0 n, if Nat.Coprime j n then μ j else 0 := by
  unfold a; rw [sum_filter]; rfl


lemma inner1 {d : ℕ} (hd : μ d ≠ 0) (m : ℕ) :
    (if Nat.Coprime m d then μ m else 0) = μ d * μ (d * m) := by
  have hsq : Squarefree d := moebius_ne_zero_iff_squarefree.1 hd
  split_ifs with h
  · rw [isMultiplicative_moebius.map_mul_of_coprime h.symm, ← mul_assoc, ← sq,
      moebius_sq_eq_one_of_squarefree hsq, one_mul]
  · have : μ (d * m) = 0 := by
      by_contra h2
      exact h (Nat.squarefree_mul_iff.1 (moebius_ne_zero_iff_squarefree.1 h2)).1.symm
    rw [this, mul_zero]

lemma conj1 (n : ℕ) (hn : 1 ≤ n) : a n = ∑ d ∈ n.divisors with μ d ≠ 0,
      ∑ m ∈ Finset.Icc 1 (n / d) with Nat.Coprime m d, μ m := by
  have step : ∀ d ∈ n.divisors.filter (fun d => μ d ≠ 0),
      ∑ m ∈ Finset.Icc 1 (n / d) with Nat.Coprime m d, μ m =
        ∑ m ∈ Ioc 0 (n / d), (if d ∣ n then μ d * μ (d * m) else 0) := by
    intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    rw [sum_filter]
    simp_rw [if_pos hd.1.1]
    apply sum_congr (by ext; simp only [mem_Icc, mem_Ioc]; omega)
    intro m _
    exact inner1 hd.2 m
  rw [sum_congr rfl step]
  have hset : n.divisors.filter (fun d => μ d ≠ 0) =
      (Ioc 0 n).filter (fun d => d ∣ n ∧ μ d ≠ 0) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), Nat.le_of_dvd (by omega) h1⟩, h1, h3⟩
    · rintro ⟨_, h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hset, sum_filter]
  have step2 : ∀ d ∈ Ioc 0 n, (if d ∣ n ∧ μ d ≠ 0 then
      ∑ m ∈ Ioc 0 (n / d), (if d ∣ n then μ d * μ (d * m) else 0) else 0) =
      ∑ m ∈ Ioc 0 (n / d), (if d ∣ n then μ d * μ (d * m) else 0) := by
    intro d _
    by_cases h2 : d ∣ n
    · by_cases h3 : μ d = 0
      · simp [h3]
      · rw [if_pos ⟨h2, h3⟩]
    · rw [if_neg (fun h => h2 h.1)]
      simp [h2]
  rw [sum_congr rfl step2, swap, a_eq]
  apply sum_congr rfl
  intro j hj
  have hj0 : j ≠ 0 := by simp at hj; omega
  have e1 : ∀ x ∈ j.divisorsAntidiagonal,
      (if x.1 ∣ n then μ x.1 * μ (x.1 * x.2) else 0) = μ j * (if x.1 ∣ n then μ x.1 else 0) := by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [hx.1]; split_ifs <;> ring
  rw [sum_congr rfl e1, ← mul_sum,
    Nat.sum_divisorsAntidiagonal (fun x _ => if x ∣ n then μ x else 0), ← sum_filter]
  have hset2 : j.divisors.filter (fun x => x ∣ n) = (Nat.gcd j n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, Nat.gcd_ne_zero_left h2⟩
    · rintro ⟨⟨h1, h3⟩, _⟩; exact ⟨⟨h1, hj0⟩, h3⟩
  rw [hset2, sum_moebius_divisors]
  simp only [Nat.Coprime]
  split_ifs <;> simp


/-- indicator of `rad q ∣ n` -/
def sI (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun q => if q ≠ 0 ∧ rad q ∣ n then 1 else 0, by simp⟩

lemma sI_apply (n q : ℕ) : sI n q = if q ≠ 0 ∧ rad q ∣ n then 1 else 0 := rfl

/-- `[gcd(j,n)=1] μ j` -/
def hI (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun j => if Nat.Coprime j n then μ j else 0, by simp⟩

lemma hI_apply (n j : ℕ) : hI n j = if Nat.Coprime j n then μ j else 0 := rfl

lemma sI_mult (n : ℕ) (hn : n ≠ 0) : (sI n).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [sI_apply, rad]
  · intro x y hxy
    simp only [sI_apply]
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hxy0 : x * y ≠ 0 := mul_ne_zero hx hy
    have e : rad (x * y) ∣ n ↔ rad x ∣ n ∧ rad y ∣ n := by
      simp only [rad]
      rw [Nat.prod_primeFactors_dvd_iff hn, Nat.prod_primeFactors_dvd_iff hn,
        Nat.prod_primeFactors_dvd_iff hn, Nat.primeFactors_mul hx hy, union_subset_iff]
    simp only [ne_eq, hxy0, hx, hy, not_false_eq_true, true_and, e]
    split_ifs <;> simp_all

lemma hI_mult (n : ℕ) : (hI n).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [hI_apply]
  · intro x y hxy
    simp only [hI_apply, Nat.coprime_mul_iff_left, isMultiplicative_moebius.map_mul_of_coprime hxy]
    split_ifs <;> simp_all

lemma sI_pow (n : ℕ) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    sI n (p ^ i) = if i = 0 then 1 else if p ∣ n then 1 else 0 := by
  rw [sI_apply]
  rcases i with _ | i
  · simp [rad]
  · simp only [rad, Nat.primeFactors_prime_pow (Nat.succ_ne_zero i) hp, prod_singleton]
    simp [hp.ne_zero]

lemma key (n : ℕ) (hn : n ≠ 0) : sI n * μ = hI n := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ ((sI_mult n hn).mul isMultiplicative_moebius)
    _ (hI_mult n)]
  intro p i hp
  rcases i with _ | k
  · simp [(sI_mult n hn).mul isMultiplicative_moebius |>.map_one, (hI_mult n).map_one]
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => sI n x * μ y),
    Nat.sum_divisors_prime_pow hp, sum_range_succ, sum_range_succ]
  have hz : ∀ i ∈ range k, sI n (p ^ i) * μ (p ^ (k + 1) / p ^ i) = 0 := by
    intro i hi
    rw [mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos, moebius_apply_prime_pow hp (by omega),
      if_neg (by omega), mul_zero]
  rw [sum_eq_zero hz, Nat.pow_div (by omega) hp.pos, Nat.pow_div (by omega) hp.pos,
    show k + 1 - k = 1 by omega, Nat.sub_self, pow_one, pow_zero, sI_pow n hp, sI_pow n hp,
    hI_apply]
  simp only [Nat.coprime_pow_left_iff (Nat.succ_pos k), Nat.Prime.coprime_iff_not_dvd hp,
    moebius_apply_prime hp, moebius_apply_prime_pow hp (Nat.succ_ne_zero k)]
  by_cases hpn : p ∣ n
  · simp [hpn]
  · rcases k with _ | k <;> simp [hpn]

lemma conj2 (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ q ∈ Finset.Icc 1 n with rad q ∣ n, mertens (n / q) := by
  have e : ∀ q ∈ Ioc 0 n, (if rad q ∣ n then mertens (n / q) else 0) =
      ∑ m ∈ Ioc 0 (n / q), sI n q * μ m := by
    intro q hq
    simp only [mem_Ioc] at hq
    rw [← mul_sum, sI_apply, if_congr (show q ≠ 0 ∧ rad q ∣ n ↔ rad q ∣ n by
      constructor <;> [exact fun h => h.2; exact fun h => ⟨by omega, h⟩]) rfl rfl]
    unfold mertens
    rw [show Icc 1 (n / q) = Ioc 0 (n / q) by ext; simp only [mem_Icc, mem_Ioc]; omega]
    split_ifs <;> simp
  rw [sum_filter, show Icc 1 n = Ioc 0 n by ext; simp only [mem_Icc, mem_Ioc]; omega,
    sum_congr rfl e, swap, a_eq]
  apply sum_congr rfl
  intro j _
  rw [← hI_apply, ← key n (by omega), mul_apply]

end OMA.S_oeis_a112399.Pf

theorem OMA.solution : type_of% @OMA.S_oeis_a112399.main :=
  ⟨OMA.S_oeis_a112399.Pf.conj1, OMA.S_oeis_a112399.Pf.conj2⟩
