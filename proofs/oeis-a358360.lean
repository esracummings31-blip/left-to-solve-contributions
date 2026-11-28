import OMAStatements.S_oeis_a358360

namespace OMA.A358360
open Finset OMA.S_oeis_a358360

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- base-3 digit sum -/
def s (n : ℕ) : ℕ := (Nat.digits 3 n).sum

lemma s_zero : s 0 = 0 := by simp [s]

lemma s_bit (m r : ℕ) (hr : r < 3) : s (3 * m + r) = r + s m := by
  rcases Nat.eq_zero_or_pos (3 * m + r) with h | h
  · have hm : m = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hm hr0; simp [s]
  · have hd : Nat.digits 3 (3 * m + r) = r :: Nat.digits 3 m := by
      rw [Nat.digits_def' (by norm_num) h]
      congr 1
      · omega
      · congr 1; omega
    simp [s, hd]

lemma s_le (n : ℕ) : s n ≤ n := Nat.digit_sum_le 3 n

lemma s_small (r : ℕ) (hr : r < 3) : s r = r := by
  have := s_bit 0 r hr
  simpa [s_zero] using this

/-- Legendre: `2 v3(n!) = n - s n`. -/
lemma leg (n : ℕ) : 2 * (padicValNat 3 n.factorial : ℤ) = (n : ℤ) - s n := by
  have h := sub_one_mul_padicValNat_factorial (p := 3) n
  have hle := s_le n
  norm_num at h
  unfold s
  have : (2 * padicValNat 3 n.factorial : ℕ) = n - (Nat.digits 3 n).sum := h
  unfold s at hle
  omega

lemma v3_fact_mono (a b : ℕ) :
    padicValNat 3 a.factorial + padicValNat 3 b.factorial ≤ padicValNat 3 (a + b).factorial := by
  have hd := Nat.factorial_mul_factorial_dvd_factorial_add a b
  rw [← padicValNat.mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)]
  exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1
    (dvd_trans pow_padicValNat_dvd hd)

lemma s_add_le (a b : ℕ) : s (a + b) ≤ s a + s b := by
  have h1 := leg a
  have h2 := leg b
  have h3 := leg (a + b)
  have h4 := v3_fact_mono a b
  rw [Nat.cast_add] at h3
  generalize padicValNat 3 a.factorial = x at h1 h4
  generalize padicValNat 3 b.factorial = y at h2 h4
  generalize padicValNat 3 (a + b).factorial = z at h3 h4
  have h4' : (x : ℤ) + y ≤ z := by exact_mod_cast h4
  have : (s (a + b) : ℤ) ≤ s a + s b := by linarith
  exact_mod_cast this

/-- `s (x+1) = s x + 1 - 2 v3 (x+1)` -/
lemma s_succ (x : ℕ) : (s (x + 1) : ℤ) = s x + 1 - 2 * padicValNat 3 (x + 1) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ x = 3 * m + r :=
      ⟨x / 3, x % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod x 3).symm⟩
    interval_cases r
    · rw [show 3 * m + 0 + 1 = 3 * m + 1 by ring, s_bit m 1 (by norm_num), s_bit m 0 (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by omega)]
      push_cast; ring
    · rw [show 3 * m + 1 + 1 = 3 * m + 2 by ring, s_bit m 2 (by norm_num), s_bit m 1 (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by omega)]
      push_cast; ring
    · rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; simp [s]
      · have ihm := ih m (by omega)
        rw [show 3 * m + 2 + 1 = 3 * (m + 1) + 0 by ring, s_bit (m + 1) 0 (by norm_num),
          s_bit m 2 (by norm_num)]
        rw [show 3 * (m + 1) + 0 = 3 * (m + 1) by ring, padicValNat.mul (by norm_num) (by omega),
          padicValNat.self (by norm_num)]
        push_cast at ihm ⊢
        linarith

/-- the closed form `C n = 3 (n % 2) + 2 s (n/2) - s n` -/
def Cf (n : ℕ) : ℤ := 3 * (n % 2 : ℕ) + 2 * (s (n / 2) : ℤ) - s n

lemma Cf_rec (n : ℕ) : Cf n = 2 * (n % 2 : ℕ) + Cf (n / 3) := by
  obtain ⟨m, ρ, hρ, rfl⟩ : ∃ m ρ, ρ < 6 ∧ n = 6 * m + ρ :=
    ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 6).symm⟩
  unfold Cf
  have e1 : (6 * m + ρ) / 2 = 3 * m + ρ / 2 := by omega
  have e2 : (6 * m + ρ) / 3 = 2 * m + ρ / 3 := by omega
  have e3 : (2 * m + ρ / 3) / 2 = m := by omega
  have e4 : 6 * m + ρ = 3 * (2 * m + ρ / 3) + ρ % 3 := by omega
  rw [e1, e2, e3, s_bit m (ρ / 2) (by omega)]
  conv_lhs => rw [e4]
  rw [s_bit _ (ρ % 3) (by omega)]
  interval_cases ρ <;> simp <;> push_cast <;> ring_nf <;> omega

/-- `G n = Σ_{k ≤ n} (n / 3^k) % 2` -/
def G (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), (n / 3 ^ k) % 2

lemma G_ext (n L : ℕ) (hL : n + 1 ≤ L) : ∑ k ∈ range L, (n / 3 ^ k) % 2 = G n := by
  unfold G
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 hL)
  intro k hk hk'
  simp only [mem_range, not_lt] at hk hk'
  have : n < 3 ^ k := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 3)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp [Nat.div_eq_of_lt this]

lemma G_rec (n : ℕ) : G n = n % 2 + G (n / 3) := by
  unfold G
  rw [Finset.sum_range_succ', pow_zero, Nat.div_one, add_comm]
  congr 1
  have : ∀ k, n / 3 ^ (k + 1) = n / 3 / 3 ^ k := by
    intro k; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  simp only [this]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact G_ext (n / 3) n (by omega)

lemma G_eq (n : ℕ) : 2 * (G n : ℤ) = Cf n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [G, Cf, s]
    · rw [G_rec, Cf_rec, ← ih (n / 3) (by omega)]
      push_cast; ring



/-- Barnes terms -/
def T (n k : ℕ) : ℕ := n.choose (2 * k) * (2 * k).choose k * 2 ^ k * 3 ^ (n - 2 * k)

lemma T_pos (n k : ℕ) (hk : 2 * k ≤ n) : 0 < T n k := by
  unfold T
  have h1 := Nat.choose_pos hk
  have h2 := Nat.choose_pos (show k ≤ 2 * k by omega)
  positivity

lemma v3_two_pow (k : ℕ) : padicValNat 3 (2 ^ k) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  omega

lemma T_mul (n k : ℕ) (hk : 2 * k ≤ n) :
    T n k * ((n - 2 * k).factorial * (k.factorial * k.factorial))
      = n.factorial * (2 ^ k * 3 ^ (n - 2 * k)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hk
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at h2
  unfold T
  calc n.choose (2 * k) * (2 * k).choose k * 2 ^ k * 3 ^ (n - 2 * k) *
        ((n - 2 * k).factorial * (k.factorial * k.factorial))
      = (n.choose (2 * k) * ((2 * k).choose k * k.factorial * k.factorial) * (n - 2 * k).factorial)
          * (2 ^ k * 3 ^ (n - 2 * k)) := by ring
    _ = n.factorial * (2 ^ k * 3 ^ (n - 2 * k)) := by
        rw [h2, h1]

lemma vT (n k : ℕ) (hk : 2 * k ≤ n) :
    2 * (padicValNat 3 (T n k) : ℤ)
      = 2 * ((n - 2 * k : ℕ) : ℤ) + 2 * s k + s (n - 2 * k) - s n := by
  have h := congrArg (padicValNat 3) (T_mul n k hk)
  have hT := (T_pos n k hk).ne'
  rw [padicValNat.mul hT (by positivity), padicValNat.mul (Nat.factorial_ne_zero _) (by positivity),
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.factorial_ne_zero _) (by positivity),
    padicValNat.mul (by positivity) (by positivity), v3_two_pow, padicValNat.prime_pow] at h
  have l1 := leg n
  have l2 := leg (n - 2 * k)
  have l3 := leg k
  generalize padicValNat 3 (T n k) = t at h ⊢
  generalize padicValNat 3 (n - 2 * k).factorial = x at h l2
  generalize padicValNat 3 k.factorial = y at h l3
  generalize padicValNat 3 n.factorial = z at h l1
  have hz : (t : ℤ) + (x + (y + y)) = z + (0 + ((n - 2 * k : ℕ) : ℤ)) := by exact_mod_cast h
  have hc : ((n - 2 * k : ℕ) : ℤ) = (n : ℤ) - 2 * k := by push_cast [Nat.cast_sub hk]; ring
  rw [hc] at l2 hz ⊢
  linarith

lemma T_min (n k : ℕ) (hk : k < n / 2) :
    padicValNat 3 (T n (n / 2)) + 1 ≤ padicValNat 3 (T n k) := by
  have h1 := vT n k (by omega)
  have h0 := vT n (n / 2) (by omega)
  obtain ⟨δ, hδ⟩ : ∃ δ, n / 2 = k + δ := ⟨n / 2 - k, by omega⟩
  have hsub := s_add_le k δ
  rw [← hδ] at hsub
  have hsd := s_le δ
  have hj0 : s (n - 2 * (n / 2)) = n - 2 * (n / 2) := s_small _ (by omega)
  rw [hj0] at h0
  have e1 : ((n - 2 * k : ℕ) : ℤ) = (n - 2 * (n / 2) : ℕ) + 2 * δ := by
    have : n - 2 * k = (n - 2 * (n / 2)) + 2 * δ := by omega
    rw [this]; push_cast; ring
  rw [e1] at h1
  have hj : ((n - 2 * (n / 2) : ℕ) : ℤ) ≤ 1 := by
    have : n - 2 * (n / 2) ≤ 1 := by omega
    exact_mod_cast this
  have hδ1 : (1 : ℤ) ≤ δ := by
    have : 1 ≤ δ := by omega
    exact_mod_cast this
  have hsub' : (s (n / 2) : ℤ) ≤ s k + s δ := by exact_mod_cast hsub
  have hsd' : (s δ : ℤ) ≤ δ := by exact_mod_cast hsd
  have hpos : (0 : ℤ) ≤ s (n - 2 * k) := by positivity
  have : (padicValNat 3 (T n (n / 2)) : ℤ) + 1 ≤ padicValNat 3 (T n k) := by linarith
  exact_mod_cast this

lemma D_pos (n : ℕ) : 0 < D n := by
  unfold D
  rw [Finset.sum_range_succ']
  simp

theorem val (n : ℕ) (hB : D n = ∑ k ∈ range (n / 2 + 1), T n k) : 2 * (a n : ℤ) = Cf n := by
  set k0 := n / 2 with hk0
  set v0 := padicValNat 3 (T n k0) with hv0
  have hD0 := (D_pos n).ne'
  have hrest : 3 ^ (v0 + 1) ∣ ∑ k ∈ range k0, T n k := by
    apply Finset.dvd_sum
    intro k hk
    rw [mem_range] at hk
    exact (padicValNat_dvd_iff_le (T_pos n k (by omega)).ne').2 (T_min n k hk)
  have hsplit : D n = ∑ k ∈ range k0, T n k + T n k0 := by rw [hB, Finset.sum_range_succ]
  have hvD : padicValNat 3 (D n) = v0 := by
    apply le_antisymm
    · by_contra hc
      rw [not_le] at hc
      have h1 : 3 ^ (v0 + 1) ∣ D n := (padicValNat_dvd_iff_le hD0).2 hc
      rw [hsplit] at h1
      have h2 : 3 ^ (v0 + 1) ∣ T n k0 := (Nat.dvd_add_right hrest).1 h1
      have := (padicValNat_dvd_iff_le (T_pos n k0 (by omega)).ne').1 h2
      omega
    · apply (padicValNat_dvd_iff_le hD0).1
      rw [hsplit]
      exact dvd_add (dvd_trans (pow_dvd_pow 3 (Nat.le_succ v0)) hrest) pow_padicValNat_dvd
  unfold a
  rw [hvD, hv0, vT n k0 (by omega)]
  unfold Cf
  have hj0 : s (n - 2 * k0) = n - 2 * k0 := s_small _ (by omega)
  rw [hj0]
  have : n - 2 * k0 = n % 2 := by omega
  rw [this]
  ring


open Polynomial in
lemma coeffA (n : ℕ) : ((X + C (1 : ℕ)) ^ n * (X + C 2) ^ n).coeff n = D n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold D
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [mem_range] at hk
  rw [coeff_X_add_C_pow, coeff_X_add_C_pow, Nat.choose_symm (by omega)]
  simp only [one_pow, Nat.cast_id, one_mul]
  rw [show n - (n - k) = k by omega]
  ring

open Polynomial in
lemma coeff_sq (r : ℕ) :
    ((X ^ 2 + C (2 : ℕ)) ^ r).coeff r = if r % 2 = 0 then r.choose (r / 2) * 2 ^ (r / 2) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ j ∈ range (r + 1), ((X ^ 2) ^ j * C (2 : ℕ) ^ (r - j) * (r.choose j : ℕ[X])).coeff r
      = if r = 2 * j then 2 ^ (r - j) * r.choose j else 0 := by
    intro j _
    rw [show (X ^ 2) ^ j * C (2 : ℕ) ^ (r - j) * (r.choose j : ℕ[X])
        = C (2 ^ (r - j) * r.choose j) * X ^ (2 * j) by
      rw [← pow_mul, C_mul, C_pow, ← C_eq_natCast]
      simp only [Nat.cast_id]; ring]
    rw [coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · rw [Finset.sum_eq_single (r / 2)]
    · rw [if_pos (by omega), show r - r / 2 = r / 2 by omega]; ring
    · intro j _ hj; rw [if_neg (by omega)]
    · intro hj; simp at hj; omega
  · apply Finset.sum_eq_zero
    intro j _; rw [if_neg (by omega)]

lemma sum_even (g : ℕ → ℕ) (hg : ∀ r, r % 2 = 1 → g r = 0) (n : ℕ) :
    ∑ r ∈ range (n + 1), g r = ∑ k ∈ range (n / 2 + 1), g (2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hg (n + 1) (by omega), add_zero, show (n + 1) / 2 = n / 2 by omega]
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega, Finset.sum_range_succ (fun k => g (2 * k)) (n / 2 + 1),
        show 2 * (n / 2 + 1) = n + 1 by omega]

open Polynomial in
lemma coeffB (n : ℕ) : ((X + C (1 : ℕ)) ^ n * (X + C 2) ^ n).coeff n = ∑ k ∈ range (n / 2 + 1), T n k := by
  rw [← mul_pow, show (X + C (1 : ℕ)) * (X + C 2) = C 3 * X + (X ^ 2 + C 2) by
    simp only [C_ofNat, map_one]; ring]
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ m ∈ range (n + 1), ((C 3 * X) ^ m * (X ^ 2 + C (2 : ℕ)) ^ (n - m) * (n.choose m : ℕ[X])).coeff n
      = n.choose (n - m) * 3 ^ m *
          (if (n - m) % 2 = 0 then (n - m).choose ((n - m) / 2) * 2 ^ ((n - m) / 2) else 0) := by
    intro m hm
    rw [mem_range] at hm
    rw [show (C 3 * X) ^ m * (X ^ 2 + C (2 : ℕ)) ^ (n - m) * (n.choose m : ℕ[X])
        = C (3 ^ m * n.choose m) * (X ^ m * (X ^ 2 + C (2 : ℕ)) ^ (n - m)) by
      rw [mul_pow, C_mul, C_pow, ← C_eq_natCast]; simp only [Nat.cast_id]; ring]
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), coeff_sq, Nat.choose_symm (by omega)]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_range_reflect]
  have hr : ∀ j ∈ range (n + 1), n.choose (n - (n + 1 - 1 - j)) * 3 ^ (n + 1 - 1 - j) *
      (if (n - (n + 1 - 1 - j)) % 2 = 0 then (n - (n + 1 - 1 - j)).choose ((n - (n + 1 - 1 - j)) / 2) *
        2 ^ ((n - (n + 1 - 1 - j)) / 2) else 0)
      = (fun r => if r % 2 = 0 then n.choose r * 3 ^ (n - r) * (r.choose (r / 2) * 2 ^ (r / 2)) else 0) j := by
    intro j hj
    rw [mem_range] at hj
    rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
    split_ifs <;> simp <;> omega
  rw [Finset.sum_congr rfl hr, sum_even _ (fun r hr => by simp [hr]) n]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [if_pos (by omega), show 2 * k / 2 = k by omega]
  unfold T
  ring

theorem barnes (n : ℕ) : D n = ∑ k ∈ range (n / 2 + 1), T n k := by
  rw [← coeffA, coeffB]

theorem two_a (n : ℕ) : 2 * (a n : ℤ) = Cf n := val n (barnes n)



lemma A989 (n : ℕ) : 2 * (A000989 n : ℤ) = 2 * s n - s (2 * n) := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 3) (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h
  have hle := s_add_le n n
  rw [show n + n = 2 * n by ring] at hle
  unfold A000989
  norm_num at h
  unfold s at hle ⊢
  omega

lemma v3_two_mul (m : ℕ) (hm : m ≠ 0) : padicValNat 3 (2 * m) = padicValNat 3 m := by
  rw [padicValNat.mul (by norm_num) hm, show padicValNat 3 2 = 0 from v3_two_pow 1, zero_add]

lemma conj2 (n : ℕ) : a n = G n := by
  have h1 := two_a n
  have h2 := G_eq n
  have : (a n : ℤ) = G n := by linarith
  exact_mod_cast this

lemma conj4 (n : ℕ) : a (2 * n) = A000989 n := by
  have h1 := two_a (2 * n)
  have h2 := A989 n
  unfold Cf at h1
  rw [show 2 * n % 2 = 0 by omega, show 2 * n / 2 = n by omega] at h1
  have : (a (2 * n) : ℤ) = A000989 n := by push_cast at h1; linarith
  exact_mod_cast this

lemma A254_eq (m : ℕ) (hm : 1 ≤ m) : (A254046 m : ℤ) = 1 + padicValNat 3 (2 * m - 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [A254046]
    split_ifs with h
    · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 2 := ⟨m / 3, by omega⟩
      rw [show (3 * t + 2 + 1) / 3 = t + 1 by omega]
      have := ih (t + 1) (by omega) (by omega)
      rw [show 2 * (3 * t + 2) - 1 = 3 * (2 * (t + 1) - 1) by omega,
        padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
      push_cast at this ⊢
      linarith
    · rw [padicValNat.eq_zero_of_not_dvd (by omega)]
      simp

lemma conj5 (n : ℕ) : a (2 * n + 1) = A000989 n + A254046 (n + 1) := by
  have h1 := two_a (2 * n + 1)
  have h2 := A989 n
  have h3 := A254_eq (n + 1) (by omega)
  have h4 := s_succ (2 * n)
  unfold Cf at h1
  rw [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega] at h1
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at h3
  have : (a (2 * n + 1) : ℤ) = A000989 n + A254046 (n + 1) := by push_cast at h1; linarith
  exact_mod_cast this

lemma A168_even (m : ℕ) : A168570 (2 * m + 1) = 0 := by
  unfold A168570
  apply padicValNat.eq_zero_of_not_dvd
  have h4 : 4 ^ m % 3 = 1 := by rw [Nat.pow_mod]; simp
  have h : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
  have hp : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  rw [h]
  omega

lemma A168_odd (m : ℕ) : A168570 (2 * m + 2) = 1 + padicValNat 3 (m + 1) := by
  unfold A168570
  have h : 2 ^ (2 * m + 2) - 1 = 4 ^ (m + 1) - 1 ^ (m + 1) := by
    rw [one_pow, show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; norm_num
  rw [h, padicValNat.pow_sub_pow (by decide) (by norm_num) (by norm_num) (by norm_num) (by omega)]
  norm_num

lemma conj3 (n : ℕ) : a n = A000989 ((n + 1) / 2) + A168570 (n + 1) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show (2 * m + 1) / 2 = m by omega, A168_even, add_zero, conj4]
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by ring, A168_odd]
    have h1 := two_a (2 * m + 1)
    have h2 := A989 (m + 1)
    have h3 := s_succ m
    have h4 := s_succ (2 * m + 1)
    unfold Cf at h1
    rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega] at h1
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, v3_two_mul (m + 1) (by omega)] at h4
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at h2 h4
    have : (a (2 * m + 1) : ℤ) = A000989 (m + 1) + (1 + padicValNat 3 (m + 1)) := by
      push_cast at h1 h2 h3 h4 ⊢; linarith
    exact_mod_cast this

lemma diff (n : ℕ) : (a (n + 1) : ℤ) - a n = (-1) ^ (n + 2) * (1 + padicValNat 3 (n + 1)) := by
  have h1 := two_a (n + 1)
  have h0 := two_a n
  unfold Cf at h1 h0
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h4 := s_succ (2 * m)
    rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega] at h1
    rw [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega] at h0
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]
    push_cast at h0 h1 h4 ⊢
    norm_num
    linarith
  · have h3 := s_succ m
    have h4 := s_succ (2 * m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at h4 h1 ⊢
    rw [v3_two_mul (m + 1) (by omega)] at h4 ⊢
    rw [show 2 * (m + 1) % 2 = 0 by omega, show 2 * (m + 1) / 2 = m + 1 by omega] at h1
    rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega] at h0
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, pow_succ, pow_mul]
    push_cast at h0 h1 h3 h4 ⊢
    norm_num
    linarith

lemma conj1 (n : ℕ) : (a n : ℤ) = ∑ k ∈ Icc 1 n, (-1 : ℤ) ^ (k + 1) * (A051064 k : ℤ) := by
  induction n with
  | zero => simp [a, D]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hA : A051064 (n + 1) = 1 + padicValNat 3 (n + 1) := by
      unfold A051064
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
    rw [hA, show n + 1 + 1 = n + 2 by ring]
    have := diff n
    rw [Nat.cast_add, Nat.cast_one]
    linarith

theorem sol : type_of% @OMA.S_oeis_a358360.main :=
  ⟨conj1, fun n => conj2 n, conj3, conj4, conj5⟩

end OMA.A358360

theorem OMA.solution : type_of% @OMA.S_oeis_a358360.main := OMA.A358360.sol
