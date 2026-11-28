import OMAStatements.S_oeis_a182936

namespace OMA.S_oeis_a182936.Pf
open OMA.S_oeis_a182936 Finset

lemma mem_S {k d : ℕ} : d ∈ (k.properDivisors).filter (fun d => 1 < d) ↔ d ∣ k ∧ d < k ∧ 1 < d := by
  simp [Nat.mem_properDivisors, and_assoc]

lemma a_one : a 1 = 0 := by decide

lemma a_prime {k : ℕ} (hk : k.Prime) : a k = 0 := by
  unfold a
  rw [show (k.properDivisors).filter (fun d => 1 < d) = ∅ by
    ext d
    simp only [mem_S, Finset.notMem_empty, iff_false, not_and]
    intro hd hlt h1
    rcases hk.eq_one_or_self_of_dvd d hd with h | h <;> omega]
  rfl

lemma a_ppow {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) : a (p ^ e) = p := by
  unfold a
  have hpe : p < p ^ e := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hmem : p ∈ ((p ^ e).properDivisors).filter (fun d => 1 < d) :=
    mem_S.2 ⟨dvd_pow_self p (by omega), hpe, hp.one_lt⟩
  apply Nat.dvd_antisymm
  · exact Finset.gcd_dvd hmem
  · apply Finset.dvd_gcd
    intro d hd
    obtain ⟨hd1, -, hd3⟩ := mem_S.1 hd
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd1
    rcases i with _ | i
    · simp at hd3
    · exact dvd_pow_self p (by omega)

lemma a_other {k : ℕ} (hk : 2 ≤ k) (hpp : ¬ IsPrimePow k) : a k = 1 := by
  unfold a
  have hk1 : k ≠ 1 := by omega
  set p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk1
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hnp : ¬ k.Prime := fun h => hpp h.prime.isPrimePow
  obtain ⟨q, hq, hqk, hqp⟩ : ∃ q, q.Prime ∧ q ∣ k ∧ q ≠ p := by
    by_contra hcon
    push Not at hcon
    have := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hd hdk => hcon _ hd hdk)
    apply hpp
    rw [isPrimePow_nat_iff]
    refine ⟨p, _, hp, ?_, this.symm⟩
    rcases Nat.eq_zero_or_pos k.primeFactorsList.length with h | h
    · rw [h, pow_zero] at this; omega
    · exact h
  have hlt : ∀ r, r.Prime → r ∣ k → r < k := by
    intro r hr hrk
    rcases (Nat.le_of_dvd (by omega) hrk).lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hr) hnp
  have m1 := mem_S.2 ⟨hpk, hlt p hp hpk, hp.one_lt⟩
  have m2 := mem_S.2 ⟨hqk, hlt q hq hqk, hq.one_lt⟩
  have h1 : ((k.properDivisors).filter (fun d => 1 < d)).gcd id ∣ p := Finset.gcd_dvd m1
  have h2 : ((k.properDivisors).filter (fun d => 1 < d)).gcd id ∣ q := Finset.gcd_dvd m2
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (Ne.symm hqp)
  have h3 := Nat.dvd_gcd h1 h2
  rw [Nat.Coprime.gcd_eq_one hcop] at h3
  exact Nat.dvd_one.1 h3

lemma term (k : ℕ) (hk : 1 ≤ k) :
    (a k : ℤ) = expMangoldt k - (if k.Prime then k else 0) - (if k = 1 then 1 else 0) := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · simp [a_one, expMangoldt, Nat.not_prime_one, not_isPrimePow_one]
  rw [if_neg (show ¬ (k = 1) by omega)]
  by_cases hpp : IsPrimePow k
  · obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff k).1 hpp
    unfold expMangoldt
    rw [if_pos hpp, hp.pow_minFac he.ne']
    rcases (show e = 1 ∨ 2 ≤ e by omega) with rfl | he2
    · rw [pow_one] at *; simp [a_prime hp, hp]
    · rw [a_ppow hp he2, if_neg (Nat.Prime.not_prime_pow' (by omega))]; simp
  · have hnp : ¬ k.Prime := fun h => hpp h.prime.isPrimePow
    unfold expMangoldt
    rw [if_neg hpp, if_neg hnp, a_other hk2 hpp]; simp

end OMA.S_oeis_a182936.Pf

open OMA.S_oeis_a182936.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a182936.main := by
  intro n hn
  push_cast
  rw [Finset.sum_congr rfl (fun k hk => term k (Finset.mem_Icc.1 hk).1), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_ite_eq' (Finset.Icc 1 n) 1]
  rw [if_pos (Finset.mem_Icc.2 ⟨le_refl 1, hn⟩)]
  push_cast
  ring
