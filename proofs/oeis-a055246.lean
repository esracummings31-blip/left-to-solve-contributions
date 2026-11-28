import OMAStatements.S_oeis_a055246

namespace OMA.A055246
open OMA.S_oeis_a055246

/-- binary digits of `m`, read in base 3. -/
def t (m : ℕ) : ℕ := Nat.ofDigits 3 (Nat.digits 2 m)

lemma t_bit (m r : ℕ) (hr : r < 2) : t (2 * m + r) = r + 3 * t m := by
  rcases Nat.eq_zero_or_pos (2 * m + r) with h | h
  · have hm : m = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hm hr0
    simp [t]
  · have hd : Nat.digits 2 (2 * m + r) = r :: Nat.digits 2 m := by
      rw [Nat.digits_def' (by norm_num) h]
      congr 1
      · omega
      · congr 1; omega
    simp only [t, hd, Nat.ofDigits_cons]

lemma gen_t (m : ℕ) : Gen (6 * t m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simpa [t] using Gen.one
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ m = 2 * q + r :=
        ⟨m / 2, m % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 2).symm⟩
      have hq := ih q (by omega)
      rw [t_bit q r hr]
      interval_cases r
      · have := Gen.f _ hq
        rwa [show 3 * (6 * t q + 1) - 2 = 6 * (0 + 3 * t q) + 1 by omega] at this
      · have := Gen.g _ hq
        rwa [show 3 * (6 * t q + 1) + 4 = 6 * (1 + 3 * t q) + 1 by ring] at this

lemma t_of_gen (x : ℕ) (hx : Gen x) : ∃ m, x = 6 * t m + 1 := by
  induction hx with
  | one => exact ⟨0, by simp [t]⟩
  | f x _ ih =>
    obtain ⟨m, rfl⟩ := ih
    refine ⟨2 * m + 0, ?_⟩
    rw [t_bit m 0 (by norm_num)]
    omega
  | g x _ ih =>
    obtain ⟨m, rfl⟩ := ih
    refine ⟨2 * m + 1, ?_⟩
    rw [t_bit m 1 (by norm_num)]
    ring

theorem sol : type_of% @OMA.S_oeis_a055246.main := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, _, rfl⟩
    exact gen_t (n - 1)
  · intro hx
    obtain ⟨m, rfl⟩ := t_of_gen x hx
    exact ⟨m + 1, by omega, by simp [a, t]⟩

end OMA.A055246

theorem OMA.solution : type_of% @OMA.S_oeis_a055246.main := OMA.A055246.sol
