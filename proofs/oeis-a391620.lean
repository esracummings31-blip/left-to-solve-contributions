import OMAStatements.S_oeis_a391620

namespace OMA.S_oeis_a391620.Pf
open OMA.S_oeis_a391620

def build : List ℕ → List ℕ
  | [] => [2]
  | a :: l => (a - (build l).headI) :: build l

lemma build_ne (l : List ℕ) : build l ≠ [] := by
  cases l <;> simp [build]

lemma build_eq (l : List ℕ) : build l = (build l).headI :: (build l).tail := by
  cases h : build l with
  | nil => exact absurd h (build_ne l)
  | cons x r => rfl

lemma fs_cons2 (x y : ℕ) (r : List ℕ) :
    firstSums (x :: y :: r) = (x + y) :: firstSums (y :: r) := by
  simp [firstSums]

lemma key : ∀ l : List ℕ, l.Pairwise (· ≥ ·) → (∀ x ∈ l, 4 ≤ x) →
    (∀ x ∈ build l, 2 ≤ x) ∧ firstSums (build l) = l ∧
    (∀ a, (∀ x ∈ l, x ≤ a) → 4 ≤ a → (build l).headI + 2 ≤ a)
  | [], _, _ => by
      refine ⟨?_, ?_, ?_⟩
      · simp [build]
      · simp [build, firstSums]
      · intro a _ ha; simp [build]; omega
  | b :: l', hs, h4 => by
      rw [List.pairwise_cons] at hs
      have h4' : ∀ x ∈ l', 4 ≤ x := fun x hx => h4 x (by simp [hx])
      have hb : 4 ≤ b := h4 b (by simp)
      obtain ⟨e2, efs, eh⟩ := key l' hs.2 h4'
      have hh2 : 2 ≤ (build l').headI := by
        apply e2; rw [build_eq l']; simp
      have hhb : (build l').headI + 2 ≤ b := eh b (fun x hx => hs.1 x hx) hb
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [build, List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact e2 x hx
      · show firstSums ((b - (build l').headI) :: build l') = b :: l'
        rw [build_eq l', fs_cons2, ← build_eq l', efs]
        congr 1; omega
      · intro a ha _
        have : b ≤ a := ha b (by simp)
        show (b - (build l').headI) + 2 ≤ a
        omega

lemma fs_ge : ∀ c : List ℕ, (∀ x ∈ c, 1 < x) → ∀ x ∈ firstSums c, 4 ≤ x
  | [], _ => by simp [firstSums]
  | [_], _ => by simp [firstSums]
  | x :: y :: r, h => by
      intro z hz
      rw [fs_cons2, List.mem_cons] at hz
      rcases hz with rfl | hz
      · have := h x (by simp); have := h y (by simp); omega
      · exact fs_ge (y :: r) (fun w hw => h w (List.mem_cons_of_mem _ hw)) z hz

end OMA.S_oeis_a391620.Pf

open OMA.S_oeis_a391620 OMA.S_oeis_a391620.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a391620.main := by
  intro n _ y
  constructor
  · intro hn
    by_contra hall
    push Not at hall
    apply hn
    have hs : (partsDesc y).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    have h4 : ∀ x ∈ partsDesc y, 4 ≤ x := by
      intro x hx
      exact hall x ((Multiset.mem_sort _).1 hx)
    obtain ⟨e2, efs, _⟩ := key _ hs h4
    exact ⟨build (partsDesc y), build_ne _, fun x hx => by have := e2 x hx; omega, efs⟩
  · rintro ⟨x, hx, hx4⟩ ⟨c, _, hc, hfs⟩
    have : x ∈ firstSums c := by
      rw [hfs]; exact (Multiset.mem_sort _).2 hx
    have := fs_ge c hc x this
    omega
