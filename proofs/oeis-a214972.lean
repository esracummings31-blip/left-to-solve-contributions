import OMAStatements.S_oeis_a214972

namespace OMA.P214972
open OMA.S_oeis_a214972

lemma kept_iff (j : ℕ) : kept j ↔ j % 3 ≠ 0 := by
  unfold kept A016777
  constructor
  · intro h h0
    exact h ⟨j / 3 + 1, by omega, by omega⟩
  · rintro h ⟨m, hm, hj⟩
    omega

def h (i : ℕ) : ℕ := i + i / 2 + 1

open Classical in
lemma count_h : ∀ i, Nat.count kept (h i) = i := by
  intro i
  induction i with
  | zero =>
    unfold h
    rw [show 0 + 0 / 2 + 1 = 1 by rfl, Nat.count_succ, Nat.count_zero]
    have : ¬ kept 0 := by rw [kept_iff]; omega
    simp [this]
  | succ i ih =>
    rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
    · have e : h (i + 1) = h i + 1 := by unfold h; omega
      rw [e, Nat.count_succ, ih]
      have : kept (h i) := by rw [kept_iff]; unfold h; omega
      simp [this]
    · have e : h (i + 1) = h i + 1 + 1 := by unfold h; omega
      rw [e, Nat.count_succ, Nat.count_succ, ih]
      have h1 : kept (h i) := by rw [kept_iff]; unfold h; omega
      have h2 : ¬ kept (h i + 1) := by rw [kept_iff]; unfold h; omega
      simp [h1, h2]

open Classical in
lemma nth_kept (i : ℕ) : Nat.nth kept i = i + i / 2 + 1 := by
  have hk : kept (h i) := by rw [kept_iff]; unfold h; omega
  have := Nat.nth_count hk
  rw [count_h] at this
  exact this

def f (x : ℕ) : ℕ := 1 + x + (x + 1) / 2

lemma stage_eq : ∀ k i, stage k i = f^[k] (i + 1) := by
  intro k
  induction k with
  | zero => intro i; simp [stage]
  | succ k ih =>
    intro i
    rw [stage, ih, nth_kept, Function.iterate_succ_apply]
    congr 1
    unfold f; omega

lemma A152009_eq (m : ℕ) : A152009 (m + 1) = f^[m] 1 := by
  unfold A152009
  rw [show m + 1 - 1 = m by omega, stage_eq]

lemma galois (x n : ℕ) (hn : 1 ≤ n) : f x ≤ n ↔ x ≤ 2 * (n - 1) / 3 := by
  unfold f; omega

lemma f_inj (x y : ℕ) (h : f x = f y) : x = y := by unfold f at h; omega

def O (n : ℕ) : Prop := ∃ m, f^[m] 1 = n

lemma O_pos (m : ℕ) : 1 ≤ f^[m] 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply']; unfold f; omega

lemma O_pred (n : ℕ) (hn : O n) (h1 : n ≠ 1) : ∃ y, O y ∧ 1 ≤ y ∧ f y = n := by
  obtain ⟨m, hm⟩ := hn
  cases m with
  | zero => simp at hm; omega
  | succ m =>
    rw [Function.iterate_succ_apply'] at hm
    exact ⟨_, ⟨m, rfl⟩, O_pos m, hm⟩

lemma O_iff (n : ℕ) : (∃ m, 1 ≤ m ∧ A152009 m = n) ↔ O n := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact ⟨m', (A152009_eq m').symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m + 1, by omega, A152009_eq m⟩

lemma a_succ (n : ℕ) : a (n + 1) = a (2 * n / 3) + 1 := by rw [a]

theorem key : ∀ n, 1 ≤ n → (O n → a n = a (n - 1) + 1) ∧ (¬ O n → a n = a (n - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
    · have : O 1 := ⟨0, rfl⟩
      refine ⟨fun _ => ?_, fun h => absurd this h⟩
      rw [a_succ]
      try simp [a]
    · have hnot : ¬ O 2 := by
        intro hO
        obtain ⟨y, -, hy1, hy⟩ := O_pred 2 hO (by omega)
        unfold f at hy; omega
      refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
      rw [a_succ]
      try simp [a, a_succ]
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨n'', hn''⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
      have ha1 : a (n' + 1) = a (2 * n' / 3) + 1 := a_succ n'
      have ha2 : a n' = a (2 * n'' / 3) + 1 := by rw [hn'', a_succ]
      rw [show n' + 1 - 1 = n' by omega]
      set G := 2 * n' / 3 with hG
      set G' := 2 * n'' / 3 with hG'
      have hGG : G = G' ∨ G = G' + 1 := by omega
      rcases hGG with heq | hsucc
      · have hnot : ¬ O (n' + 1) := by
          intro hO
          obtain ⟨y, -, hy1, hy⟩ := O_pred _ hO (by omega)
          have h1 := (galois y (n' + 1) (by omega)).1 (by omega)
          have h2 : ¬ f y ≤ n' := by omega
          rw [galois y n' (by omega)] at h2
          have : 2 * (n' + 1 - 1) / 3 = G := by omega
          have : 2 * (n' - 1) / 3 = G' := by omega
          omega
        refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
        rw [ha1, ha2, heq]
      · have hG1 : 1 ≤ G := by omega
        have hGlt : G < n' + 1 := by omega
        have hfG : f G = n' + 1 := by
          have h1 : f G ≤ n' + 1 := (galois G (n' + 1) (by omega)).2 (by omega)
          have h2 : ¬ f G ≤ n' := by
            rw [galois G n' (by omega)]; omega
          omega
        have hOiff : O (n' + 1) ↔ O G := by
          constructor
          · intro hO
            obtain ⟨y, hy, -, hfy⟩ := O_pred _ hO (by omega)
            have := f_inj y G (hfy.trans hfG.symm)
            rw [← this]; exact hy
          · rintro ⟨m, hm⟩
            refine ⟨m + 1, ?_⟩
            rw [Function.iterate_succ_apply', hm, hfG]
        obtain ⟨ihA, ihB⟩ := ih G hGlt hG1
        have hGm : G - 1 = G' := by omega
        rw [hGm] at ihA ihB
        refine ⟨fun hO => ?_, fun hO => ?_⟩
        · rw [ha1, ha2, ihA (hOiff.1 hO)]
        · rw [ha1, ha2, ihB (fun h => hO (hOiff.2 h))]

end OMA.P214972

open OMA.P214972 OMA.S_oeis_a214972 in
theorem OMA.solution : type_of% @OMA.S_oeis_a214972.main := by
  intro n hn
  obtain ⟨hA, hB⟩ := key n hn
  exact ⟨fun h => hA ((O_iff n).1 h), fun h => hB (fun h' => h ((O_iff n).2 h'))⟩
