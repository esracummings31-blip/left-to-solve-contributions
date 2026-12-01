import OMAStatements.S_oeis_a337276

open OMA.S_oeis_a337276

-- The set defining `next [2, 1]` contains 0 (gcd 0 2 = 2, gcd 0 1 = 1, 3 ∣ 0, ¬ 3 ∣ 2),
-- so the formalized sequence is 1, 2, 0, 0, ... and 6 = 2 * 3 never appears.
lemma next_21 : next [2, 1] = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨by decide, by decide, by decide, 3, by norm_num, dvd_zero 3, by norm_num⟩

lemma next_zero_head (L : List ℕ) : next (0 :: L) = 0 := by
  unfold next
  have : {m : ℕ | m ∉ 0 :: L ∧ 1 < Nat.gcd m ((0 :: L).getD 0 0) ∧
      Nat.gcd m ((0 :: L).getD 1 0) = 1 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ p ∣ (0 :: L).getD 0 0} = ∅ := by
    ext m
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, -, p, -, -, hp⟩
    exact hp (by simp)
  rw [this, Nat.sInf_empty]

lemma terms_succ_head (k : ℕ) : (terms (k + 1)).head? = some 0 := by
  induction k with
  | zero => simp [terms, next_21]
  | succ k ih =>
    show (next (terms (k + 1)) :: terms (k + 1)).head? = some 0
    cases h : terms (k + 1) with
    | nil => simp [h] at ih
    | cons x L =>
      rw [h] at ih
      simp at ih
      subst ih
      simp [next_zero_head]

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_mem (k : ℕ) : ∀ x ∈ terms k, x = 0 ∨ x = 1 ∨ x = 2 := by
  induction k with
  | zero => intro x hx; simp [terms] at hx; omega
  | succ k ih =>
    intro x hx
    have hh := terms_succ_head k
    cases h : terms (k + 1) with
    | nil => simp [h] at hh
    | cons y L =>
      rw [h] at hx hh
      simp at hh
      subst hh
      have hk : terms (k + 1) = next (terms k) :: terms k := rfl
      rw [h] at hk
      simp only [List.cons.injEq] at hk
      rcases List.mem_cons.mp hx with rfl | hx
      · left; rfl
      · exact ih x (hk.2 ▸ hx)

lemma wolley_le_two (k : ℕ) : wolley k ≤ 2 := by
  unfold wolley
  rw [List.getD_eq_getElem?_getD]
  cases h : (terms k).reverse[k - 1]? with
  | none => simp
  | some x =>
    have : x ∈ terms k := List.mem_reverse.mp (List.mem_of_getElem? h)
    rcases terms_mem k x this with rfl | rfl | rfl <;> simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337276.main) := by
  intro h
  obtain ⟨k, -, hk⟩ := h 3 (by decide)
  have := wolley_le_two k
  omega
