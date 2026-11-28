import OMAStatements.S_oeis_a365498

namespace OMA.A365498
open Finset ArithmeticFunction OMA.S_oeis_a365498

lemma notin_fact {n p : ℕ} (h : p ∉ n.primeFactors) : n.factorization p = 0 := by
  rw [← Nat.support_factorization] at h; exact Finsupp.notMem_support_iff.mp h

lemma g_mul {m n : ℕ} (h : Nat.Coprime m n) (hm : m ≠ 0) (hn : n ≠ 0) :
    g (m * n) = g m * g n := by
  unfold g
  rw [Nat.Coprime.primeFactors_mul h, prod_union h.disjoint_primeFactors]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have : p ∉ n.primeFactors := fun h2 => disjoint_left.mp h.disjoint_primeFactors hp h2
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, notin_fact this, add_zero]
  · apply prod_congr rfl
    intro p hp
    have : p ∉ m.primeFactors := fun h2 => disjoint_left.mp h.disjoint_primeFactors h2 hp
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, notin_fact this, zero_add]

def G : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else g n, by simp⟩

lemma G_apply {n : ℕ} (hn : n ≠ 0) : G n = g n := by
  show (if n = 0 then 0 else g n) = g n
  rw [if_neg hn]

lemma G_mult : IsMultiplicative G := by
  refine ⟨?_, ?_⟩
  · rw [G_apply one_ne_zero]; simp [g]
  · intro m n h
    by_cases hm : m = 0
    · subst hm; show G (0 * n) = G 0 * G n; simp [G]
    by_cases hn : n = 0
    · subst hn; show G (m * 0) = G m * G 0; simp [G]
    rw [G_apply (mul_ne_zero hm hn), G_apply hm, G_apply hn, g_mul h hm hn]

lemma g_pp {p i : ℕ} (hp : p.Prime) : g (p ^ i) = c i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [g, c]
  · unfold g
    rw [Nat.primeFactors_prime_pow hi.ne' hp, prod_singleton, hp.factorization_pow,
      Finsupp.single_eq_same]

lemma csum3 (k : ℕ) : ∑ i ∈ range (k + 4), c i = 1 := by
  induction k with
  | zero => simp [sum_range_succ, c]
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, sum_range_succ, ih]
    simp [c]

lemma csum (e : ℕ) (he : 1 ≤ e) :
    ∑ i ∈ range (e + 1), c i = (if e = 1 then 2 else 1) * (if e = 2 then 2 else 1) := by
  rcases (show e = 1 ∨ e = 2 ∨ ∃ k, e = k + 3 by
    rcases e with _ | _ | _ | k
    · omega
    · left; rfl
    · right; left; rfl
    · right; right; exact ⟨k, rfl⟩) with rfl | rfl | ⟨k, rfl⟩
  · simp [sum_range_succ, c]
  · simp [sum_range_succ, c]
  · rw [show k + 3 + 1 = k + 4 by ring, csum3, if_neg (by omega), if_neg (by omega)]; norm_num

theorem sol : type_of% @OMA.S_oeis_a365498.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  set F : ArithmeticFunction ℤ := (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * G with hF
  have hFm : IsMultiplicative F := isMultiplicative_zeta.natCast.mul G_mult
  have hFa : ∀ m : ℕ, m ≠ 0 → F m = a m := by
    intro m hm
    rw [hF, coe_zeta_mul_apply]
    unfold a
    apply sum_congr rfl
    intro d hd
    exact G_apply (Nat.pos_of_mem_divisors hd).ne'
  have hFpp : ∀ p k : ℕ, p.Prime → F (p ^ k) = ∑ i ∈ range (k + 1), c i := by
    intro p k hp
    rw [hF, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
    apply sum_congr rfl
    intro i _
    rw [G_apply (pow_ne_zero _ hp.ne_zero), g_pp hp]
  rw [← hFa n hn0, hFm.multiplicative_factorization F hn0]
  unfold a056671 a368885 Finsupp.prod
  rw [Nat.support_factorization, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  show F (p ^ _) = _
  rw [hFpp p _ hpp, csum _ ((hpp.dvd_iff_one_le_factorization hn0).mp
    (Nat.dvd_of_mem_primeFactors hp))]

end OMA.A365498

theorem OMA.solution : type_of% @OMA.S_oeis_a365498.main := OMA.A365498.sol
