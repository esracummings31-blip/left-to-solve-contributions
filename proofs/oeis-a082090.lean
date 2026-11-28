import OMAStatements.S_oeis_a082090

namespace OMA.P82090
open OMA.S_oeis_a082090

lemma pc_lt {a q b : ℕ} (hq : q.Prime) (haq : a < q) (hqb : q ≤ b) :
    Nat.primeCounting a < Nat.primeCounting b := by
  unfold Nat.primeCounting Nat.primeCounting'
  calc Nat.count Nat.Prime (a + 1) ≤ Nat.count Nat.Prime q := Nat.count_monotone _ (by omega)
    _ < Nat.count Nat.Prime (b + 1) := Nat.count_strict_mono hq (by omega)

lemma pc_pow (j : ℕ) : j ≤ Nat.primeCounting (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ j) (by positivity)
    have := pc_lt hq h1 (by rw [pow_succ]; omega : q ≤ 2 ^ (j + 1))
    omega

lemma p_le {p : ℕ} (hp : p.Prime) : p ≤ 2 ^ Nat.primeCounting p := by
  by_contra h
  push Not at h
  have h1 := pc_lt hp h le_rfl
  have h2 := pc_pow (Nat.primeCounting p)
  omega

lemma pc_succ_le {p : ℕ} (hp : p.Prime) : Nat.primeCounting p + 1 ≤ p := by
  have h2 := hp.two_le
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  refine (Nat.add_le_add_right (Finset.card_le_card (t := Finset.Icc 2 p) ?_) 1).trans ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    have := hx.2.two_le
    simp only [Finset.mem_Icc]; omega
  · simp only [Nat.card_Icc]; omega

lemma prod_le (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
    l.prod ≤ 2 ^ (l.map Nat.primeCounting).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (p_le (hl x (by simp))) (ih fun p hp => hl p (by simp [hp]))

lemma sum_lt (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
    (l.map Nat.primeCounting).sum + 1 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have hx := pc_succ_le (hl x (by simp))
    have ht := ih fun p hp => hl p (by simp [hp])
    have h2 := (hl x (by simp)).two_le
    have hm := Nat.mul_le_mul hx ht
    have he : (x.primeCounting + 1) * ((List.map Nat.primeCounting t).sum + 1) =
        x.primeCounting * (List.map Nat.primeCounting t).sum + x.primeCounting +
          (List.map Nat.primeCounting t).sum + 1 := by ring
    omega

lemma le_pow_f (n : ℕ) : n ≤ 2 ^ A056239 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have := prod_le n.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
  rwa [Nat.prod_primeFactorsList (by omega)] at this

lemma f_lt (n : ℕ) (hn : 1 ≤ n) : A056239 n < n := by
  have := sum_lt n.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList (by omega)] at this
  unfold A056239; omega

lemma fuel_eq : ∀ (f1 f2 m : ℕ), m < f1 → m < f2 → lenFuel f1 m = lenFuel f2 m := by
  intro f1
  induction f1 with
  | zero => intro f2 m h; omega
  | succ f1 ih =>
    intro f2 m h1 h2
    obtain ⟨f2, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by omega⟩
    simp only [lenFuel]
    split_ifs with hm
    · rfl
    · have := f_lt m (by omega)
      rw [ih f2 _ (by omega) (by omega)]

lemma L_zero : A082090 0 = 1 := by simp [A082090, lenFuel]

lemma L_succ (m : ℕ) (hm : 1 ≤ m) : A082090 m = 1 + A082090 (A056239 m) := by
  have := f_lt m hm
  unfold A082090
  rw [lenFuel, if_neg (by omega), fuel_eq m (A056239 m + 1) _ (by omega) (by omega)]

lemma L_pos (m : ℕ) : 1 ≤ A082090 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [L_zero]
  · rw [L_succ m hm]; omega

lemma L_one (m : ℕ) (h : A082090 m = 1) : m = 0 := by
  by_contra hm
  rw [L_succ m (by omega)] at h
  have := L_pos (A056239 m); omega

lemma f_two_pow (t : ℕ) : A056239 (2 ^ t) = t := by
  unfold A056239
  rw [Nat.prime_two.primeFactorsList_pow, List.map_replicate, List.sum_replicate]
  have : Nat.primeCounting 2 = 1 := by decide
  rw [this, smul_eq_mul, mul_one]

lemma tower_pos (j : ℕ) : 1 ≤ tower j := by
  cases j with
  | zero => simp [tower]
  | succ j => simp only [tower]; exact Nat.one_le_two_pow

lemma L_tower (j : ℕ) : A082090 (tower j) = j + 2 := by
  induction j with
  | zero =>
    show A082090 1 = 2
    rw [L_succ 1 le_rfl]
    have : A056239 1 = 0 := by simp [A056239]
    rw [this, L_zero]
  | succ j ih =>
    show A082090 (2 ^ tower j) = j + 1 + 2
    rw [L_succ _ Nat.one_le_two_pow, f_two_pow, ih]; omega

lemma L_upper (j : ℕ) : ∀ n, A082090 n = j + 2 → n ≤ tower j := by
  induction j with
  | zero =>
    intro n h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [tower]
    rw [L_succ n hn] at h
    have h0 := L_one _ (by omega : A082090 (A056239 n) = 1)
    have := le_pow_f n
    rw [h0] at this; simpa [tower] using this
  | succ j ih =>
    intro n h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    rw [L_succ n hn] at h
    have h1 := ih _ (by omega : A082090 (A056239 n) = j + 2)
    calc n ≤ 2 ^ A056239 n := le_pow_f n
      _ ≤ 2 ^ tower j := Nat.pow_le_pow_right (by norm_num) h1
      _ = tower (j + 1) := rfl

theorem final : ∀ k : ℕ, 2 ≤ k →
    A082090 (tower (k - 2)) = k ∧ ∀ n : ℕ, 1 ≤ n → A082090 n = k → n ≤ tower (k - 2) := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [show j + 2 - 2 = j by omega]
  exact ⟨L_tower j, fun n _ h => L_upper j n h⟩

end OMA.P82090

open OMA.P82090 OMA.S_oeis_a082090 in
theorem OMA.solution : type_of% @OMA.S_oeis_a082090.main := final
