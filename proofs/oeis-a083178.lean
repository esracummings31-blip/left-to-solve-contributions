import OMAStatements.S_oeis_a083178

namespace OMA.A083178

/-- The maximum product of a list of positive integers with sum `n` (A000792). -/
def M (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n % 3 = 0 then 3 ^ (n / 3) else if n % 3 = 2 then 2 * 3 ^ (n / 3)
  else 4 * 3 ^ (n / 3 - 1)

lemma M_rec (s : ℕ) (hs : 2 ≤ s) : M (s + 3) = 3 * M s := by
  unfold M
  have h1 : s + 3 ≠ 1 := by omega
  have h2 : s ≠ 1 := by omega
  have hd : (s + 3) / 3 = s / 3 + 1 := by omega
  have hm : (s + 3) % 3 = s % 3 := by omega
  simp only [h1, h2, if_false, hd, hm]
  split_ifs with h3 h4
  · ring
  · ring
  · have : s / 3 + 1 - 1 = (s / 3 - 1) + 1 := by omega
    rw [this]; ring

lemma M_pos (n : ℕ) : 0 < M n := by
  unfold M; split_ifs <;> positivity

lemma step (s d : ℕ) (hd : d < 10) : d * M s ≤ M (s + d) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases hs : s < 5
    · interval_cases s <;> interval_cases d <;> decide
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
      have e : t + 3 + d = (t + d) + 3 := by ring
      rw [M_rec t (by omega), e, M_rec (t + d) (by omega)]
      have := ih t (by omega)
      nlinarith

lemma step_strict (s d : ℕ) (hd : d < 10) (hd' : d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 4) (hsd : 2 ≤ s + d) :
    d * M s < M (s + d) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases hs : s < 5
    · interval_cases s <;> interval_cases d <;> simp_all <;> decide
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
      have e : t + 3 + d = (t + d) + 3 := by ring
      rw [M_rec t (by omega), e, M_rec (t + d) (by omega)]
      by_cases ht : 2 ≤ t + d
      · have := ih t (by omega) ht
        nlinarith
      · omega

lemma prod_le (L : List ℕ) (hL : ∀ x ∈ L, x < 10) : L.prod ≤ M L.sum := by
  induction L with
  | nil => decide
  | cons d L ih =>
    simp only [List.prod_cons, List.sum_cons]
    have h1 := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    have h2 := step L.sum d (hL d (List.mem_cons_self))
    rw [add_comm]
    calc d * L.prod ≤ d * M L.sum := Nat.mul_le_mul_left _ h1
      _ ≤ _ := h2

lemma prod_lt (L : List ℕ) (hL : ∀ x ∈ L, x < 10) (d : ℕ) (hdL : d ∈ L)
    (hd' : d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 4) (hs : 2 ≤ L.sum) : L.prod < M L.sum := by
  have hp := List.perm_cons_erase hdL
  rw [hp.prod_eq, hp.sum_eq] at *
  simp only [List.prod_cons, List.sum_cons] at *
  have h1 := prod_le (L.erase d) (fun x hx => hL x (List.mem_of_mem_erase hx))
  have h2 := step_strict (L.erase d).sum d (hL d hdL) hd' (by omega)
  rw [add_comm]
  calc d * (L.erase d).prod ≤ d * M (L.erase d).sum := Nat.mul_le_mul_left _ h1
    _ < _ := h2


lemma M_three (k : ℕ) : M (3 * k + 3) = 3 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3 * (k + 1) + 3 = (3 * k + 3) + 3 by ring, M_rec _ (by omega), ih]; ring

lemma M_two (k : ℕ) : M (3 * k + 2) = 2 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, M_rec _ (by omega), ih]; ring

lemma M_four (k : ℕ) : M (3 * k + 4) = 4 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3 * (k + 1) + 4 = (3 * k + 4) + 3 by ring, M_rec _ (by omega), ih]; ring

lemma pow23_inj {a b c d : ℕ} (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) : a = c ∧ b = d := by
  have key : ∀ x y : ℕ, (2 ^ x * 3 ^ y).factorization 2 = x ∧ (2 ^ x * 3 ^ y).factorization 3 = y := by
    intro x y
    rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  exact ⟨(key a b).1.symm.trans (h ▸ (key c d).1), (key a b).2.symm.trans (h ▸ (key c d).2)⟩

lemma counts (L : List ℕ) (hL : ∀ x ∈ L, x = 2 ∨ x = 3 ∨ x = 4) :
    L.prod = 2 ^ (L.count 2) * 3 ^ (L.count 3) * 4 ^ (L.count 4) ∧
    L.sum = 2 * L.count 2 + 3 * L.count 3 + 4 * L.count 4 ∧
    L.length = L.count 2 + L.count 3 + L.count 4 := by
  induction L with
  | nil => simp
  | cons d L ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    rcases hL d List.mem_cons_self with rfl | rfl | rfl
    · have c2 : List.count 2 (2 :: L) = List.count 2 L + 1 := by simp
      have c3 : List.count 3 (2 :: L) = List.count 3 L := by simp
      have c4 : List.count 4 (2 :: L) = List.count 4 L := by simp
      rw [c2, c3, c4, List.prod_cons, List.sum_cons, List.length_cons, h1, h2, h3]
      refine ⟨by ring, by ring, by ring⟩
    · have c2 : List.count 2 (3 :: L) = List.count 2 L := by simp
      have c3 : List.count 3 (3 :: L) = List.count 3 L + 1 := by simp
      have c4 : List.count 4 (3 :: L) = List.count 4 L := by simp
      rw [c2, c3, c4, List.prod_cons, List.sum_cons, List.length_cons, h1, h2, h3]
      refine ⟨by ring, by ring, by ring⟩
    · have c2 : List.count 2 (4 :: L) = List.count 2 L := by simp
      have c3 : List.count 3 (4 :: L) = List.count 3 L := by simp
      have c4 : List.count 4 (4 :: L) = List.count 4 L + 1 := by simp
      rw [c2, c3, c4, List.prod_cons, List.sum_cons, List.length_cons, h1, h2, h3]
      refine ⟨by ring, by ring, by ring⟩

/-- The number whose decimal digits are `k` threes. -/
def rep (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate k 3)

lemma rep_succ (k : ℕ) : rep (k + 1) = 3 + 10 * rep k := by
  simp [rep, List.replicate_succ, Nat.ofDigits_cons]

def R : ℕ → ℕ
  | 0 => 0
  | t + 1 => 1 + 10 * R t

/-- Replacing threes by twos costs at least `R (number of twos)`. -/
lemma deficiency (L : List ℕ) (hL : ∀ x ∈ L, x = 2 ∨ x = 3) :
    Nat.ofDigits 10 L + R (L.count 2) ≤ rep L.length := by
  induction L with
  | nil => simp [rep, R]
  | cons d L ih =>
    have h := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons, rep_succ, Nat.ofDigits_cons]
    rcases hL d List.mem_cons_self with rfl | rfl
    · simp only [List.count_cons_self, R]
      omega
    · have : List.count 2 (3 :: L) = List.count 2 L := by simp
      rw [this]
      omega

lemma pow_le_rep (k : ℕ) : 10 ^ k ≤ 3 * rep k + 1 := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep_succ, pow_succ]; omega


open OMA.S_oeis_a083178

lemma digits_lt (m : ℕ) : ∀ x ∈ Nat.digits 10 m, x < 10 :=
  fun _ hx => Nat.digits_lt_base (by norm_num) hx

lemma prod_le_M (m : ℕ) : digitProd m ≤ M (digitSum m) :=
  prod_le _ (digits_lt m)

lemma struct (n m : ℕ) (hn : 2 ≤ n) (hs : digitSum m = n) (hp : digitProd m = M n) :
    ∀ x ∈ Nat.digits 10 m, x = 2 ∨ x = 3 ∨ x = 4 := by
  intro x hx
  by_contra h
  push Not at h
  have hs' : (Nat.digits 10 m).sum = n := hs
  have := prod_lt (Nat.digits 10 m) (digits_lt m) x hx ⟨h.1, h.2.1, h.2.2⟩ (by omega)
  have hp' : (Nat.digits 10 m).prod = M n := hp
  rw [hs', hp'] at this
  exact lt_irrefl _ this

lemma a_eq (n : ℕ) (L : List ℕ) (hL : ∀ x ∈ L, x = 2 ∨ x = 3) (hsum : L.sum = n)
    (hprod : L.prod = M n)
    (hbig : ∀ m, digitSum m = n → digitProd m = M n → m ≤ Nat.ofDigits 10 L) :
    a n = Nat.ofDigits 10 L := by
  have hL10 : ∀ x ∈ L, x < 10 := fun x hx => by rcases hL x hx with h | h <;> omega
  have hlast : ∀ h : L ≠ [], L.getLast h ≠ 0 := fun h => by
    rcases hL _ (List.getLast_mem h) with e | e <;> omega
  have hd : Nat.digits 10 (Nat.ofDigits 10 L) = L := Nat.digits_ofDigits 10 (by norm_num) L hL10 hlast
  have hsL : digitSum (Nat.ofDigits 10 L) = n := by simp [digitSum, hd, hsum]
  have hpL : digitProd (Nat.ofDigits 10 L) = M n := by simp [digitProd, hd, hprod]
  apply IsGreatest.csSup_eq
  refine ⟨⟨hsL, fun m' hm' => ?_⟩, fun m hm => ?_⟩
  · rw [hpL, ← hm']; exact prod_le_M m'
  · obtain ⟨hs, hopt⟩ := hm
    have h1 := hopt _ hsL
    rw [hpL] at h1
    have h2 : digitProd m ≤ M n := hs ▸ prod_le_M m
    exact hbig m hs (le_antisymm h2 h1)

/-- Shape of an optimal digit list: counts of twos, threes, fours. -/
lemma shape (n m : ℕ) (hn : 2 ≤ n) (hs : digitSum m = n) (hp : digitProd m = M n) :
    let L := Nat.digits 10 m
    (∀ x ∈ L, x = 2 ∨ x = 3 ∨ x = 4) ∧
    2 ^ (L.count 2 + 2 * L.count 4) * 3 ^ L.count 3 = M n ∧
    n = 2 * L.count 2 + 3 * L.count 3 + 4 * L.count 4 ∧
    L.length = L.count 2 + L.count 3 + L.count 4 := by
  intro L
  have hst := struct n m hn hs hp
  obtain ⟨hP, hS, hLen⟩ := counts L hst
  refine ⟨hst, ?_, ?_, hLen⟩
  · have hp' : L.prod = M n := hp
    rw [← hp', hP, pow_add, pow_mul]; norm_num; ring
  · have hs' : L.sum = n := hs
    omega

lemma two_three {L : List ℕ} (hL : ∀ x ∈ L, x = 2 ∨ x = 3 ∨ x = 4) (h4 : L.count 4 = 0) :
    ∀ x ∈ L, x = 2 ∨ x = 3 := by
  intro x hx
  rcases hL x hx with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · subst h; have := List.count_pos_iff.mpr hx; omega

lemma a_three (k : ℕ) : a (3 * k + 3) = rep (k + 1) := by
  apply a_eq _ (List.replicate (k + 1) 3)
  · intro x hx; simp at hx; omega
  · simp [List.sum_replicate]; ring
  · rw [M_three]; simp
  · intro m hs hp
    obtain ⟨hst, hpow, hn, hlen⟩ := shape _ m (by omega) hs hp
    rw [M_three] at hpow
    obtain ⟨e1, e2⟩ := pow23_inj (hpow.trans (by ring : 3 ^ (k + 1) = 2 ^ 0 * 3 ^ (k + 1)))
    have h23 := two_three hst (by omega)
    have hrep : Nat.digits 10 m = List.replicate (k + 1) 3 := by
      rw [List.eq_replicate_iff]
      refine ⟨by omega, fun x hx => ?_⟩
      rcases h23 x hx with h | h
      · subst h; have := List.count_pos_iff.mpr hx; omega
      · exact h
    rw [← Nat.ofDigits_digits 10 m, hrep]

lemma a_two (k : ℕ) : a (3 * k + 2) = 2 + 10 * rep k := by
  have e : Nat.ofDigits 10 (2 :: List.replicate k 3) = 2 + 10 * rep k := by
    rw [Nat.ofDigits_cons]; rfl
  rw [← e]
  apply a_eq _ (2 :: List.replicate k 3)
  · intro x hx; simp at hx; omega
  · simp [List.sum_replicate]; ring
  · rw [M_two]; simp
  · intro m hs hp
    obtain ⟨hst, hpow, hn, hlen⟩ := shape _ m (by omega) hs hp
    rw [M_two] at hpow
    obtain ⟨e1, e2⟩ := pow23_inj (hpow.trans (by ring : 2 * 3 ^ k = 2 ^ 1 * 3 ^ k))
    have h23 := two_three hst (by omega)
    have hdef := deficiency _ h23
    have hc2 : (Nat.digits 10 m).count 2 = 1 := by omega
    rw [hc2, hlen, show List.count 2 (Nat.digits 10 m) + List.count 3 (Nat.digits 10 m) +
      List.count 4 (Nat.digits 10 m) = k + 1 by omega, rep_succ, Nat.ofDigits_digits] at hdef
    rw [e]
    simp [R] at hdef
    omega

lemma a_four (k : ℕ) : a (3 * k + 4) = 22 + 100 * rep k := by
  have e : Nat.ofDigits 10 (2 :: 2 :: List.replicate k 3) = 22 + 100 * rep k := by
    rw [Nat.ofDigits_cons, Nat.ofDigits_cons]; unfold rep; ring
  rw [← e]
  apply a_eq _ (2 :: 2 :: List.replicate k 3)
  · intro x hx; simp at hx; omega
  · simp [List.sum_replicate]; ring
  · rw [M_four]; simp; ring
  · intro m hs hp
    obtain ⟨hst, hpow, hn, hlen⟩ := shape _ m (by omega) hs hp
    rw [M_four] at hpow
    obtain ⟨e1, e2⟩ := pow23_inj (hpow.trans (by ring : 4 * 3 ^ k = 2 ^ 2 * 3 ^ k))
    rw [e]
    by_cases h4 : (Nat.digits 10 m).count 4 = 0
    · have h23 := two_three hst h4
      have hdef := deficiency _ h23
      have hc2 : (Nat.digits 10 m).count 2 = 2 := by omega
      rw [hc2, hlen, show List.count 2 (Nat.digits 10 m) + List.count 3 (Nat.digits 10 m) +
        List.count 4 (Nat.digits 10 m) = k + 1 + 1 by omega, rep_succ, rep_succ,
        Nat.ofDigits_digits] at hdef
      simp [R] at hdef
      omega
    · have hlt := Nat.lt_base_pow_length_digits (b := 10) (m := m) (by norm_num)
      rw [hlen, show List.count 2 (Nat.digits 10 m) + List.count 3 (Nat.digits 10 m) +
        List.count 4 (Nat.digits 10 m) = k + 1 by omega, pow_succ] at hlt
      have := pow_le_rep k
      omega

theorem solution_main : ∀ n : ℕ, 10 < n →
    (a n : ℤ) = 10 * (a (n - 3) : ℤ) + (a (n - 6) : ℤ) - 10 * (a (n - 9) : ℤ) := by
  intro n hn
  obtain ⟨j, hj⟩ : ∃ j, n = 3 * j + 11 ∨ n = 3 * j + 12 ∨ n = 3 * j + 13 :=
    ⟨(n - 11) / 3, by omega⟩
  rcases hj with rfl | rfl | rfl
  · rw [show 3 * j + 11 = 3 * (j + 3) + 2 by ring, show 3 * (j + 3) + 2 - 3 = 3 * (j + 2) + 2 by omega,
      show 3 * (j + 3) + 2 - 6 = 3 * (j + 1) + 2 by omega, show 3 * (j + 3) + 2 - 9 = 3 * j + 2 by omega]
    simp only [a_two, rep_succ]; push_cast; ring
  · rw [show 3 * j + 12 = 3 * (j + 3) + 3 by ring, show 3 * (j + 3) + 3 - 3 = 3 * (j + 2) + 3 by omega,
      show 3 * (j + 3) + 3 - 6 = 3 * (j + 1) + 3 by omega, show 3 * (j + 3) + 3 - 9 = 3 * j + 3 by omega]
    simp only [a_three, rep_succ]; push_cast; ring
  · rw [show 3 * j + 13 = 3 * (j + 3) + 4 by ring, show 3 * (j + 3) + 4 - 3 = 3 * (j + 2) + 4 by omega,
      show 3 * (j + 3) + 4 - 6 = 3 * (j + 1) + 4 by omega, show 3 * (j + 3) + 4 - 9 = 3 * j + 4 by omega]
    simp only [a_four, rep_succ]; push_cast; ring

end OMA.A083178

theorem OMA.solution : type_of% @OMA.S_oeis_a083178.main := OMA.A083178.solution_main
