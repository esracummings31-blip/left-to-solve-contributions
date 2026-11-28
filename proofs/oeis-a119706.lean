import OMAStatements.S_oeis_a119706

namespace OMA.A119706
open Finset OMA.S_oeis_a119706

lemma len_ic {α : Type*} (x : α) :
    ∀ ls : List (List α), ls ≠ [] →
      ([x].intercalate ls).length + 1 = (ls.map (fun l => l.length + 1)).sum
  | [], h => absurd rfl h
  | [l], _ => by simp
  | l :: l' :: zs, _ => by
    rw [List.intercalate_cons_cons]
    have ih := len_ic x (l' :: zs) (by simp)
    simp only [List.length_append, List.length_singleton, List.map_cons, List.sum_cons] at ih ⊢
    omega

lemma foldr_sub :
    ∀ L : List ℕ, L ≠ [] → (∀ b ∈ L, 0 < b) →
      L.foldr max 0 = (L.map (fun b => b - 1)).foldr max 0 + 1
  | [], h, _ => absurd rfl h
  | [b], _, hp => by
    have := hp b (by simp)
    simp; omega
  | b :: c :: L, _, hp => by
    have ih := foldr_sub (c :: L) (by simp) (fun x hx => hp x (by simp [hx]))
    have hb := hp b (by simp)
    simp only [List.foldr_cons, List.map_cons] at ih ⊢
    rw [ih]; omega

/-- word of a composition of `n+1`. -/
def word {n : ℕ} (c : Composition (n + 1)) : List Bool :=
  [false].intercalate (c.blocks.map (fun b => List.replicate (b - 1) true))

lemma blocks_ne_nil {n : ℕ} (c : Composition (n + 1)) : c.blocks ≠ [] := by
  intro h
  have := c.blocks_sum
  rw [h] at this
  simp at this

lemma word_length {n : ℕ} (c : Composition (n + 1)) : (word c).length = n := by
  have h := len_ic false (c.blocks.map (fun b => List.replicate (b - 1) true))
    (by simp [blocks_ne_nil c])
  have hs : ((c.blocks.map (fun b => List.replicate (b - 1) true)).map
      (fun l => l.length + 1)).sum = c.blocks.sum := by
    rw [List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id c.blocks]
    refine List.map_congr_left (fun b hb => ?_)
    have := c.blocks_pos hb
    simp; omega
  rw [hs, c.blocks_sum] at h
  unfold word
  omega

def toVec {n : ℕ} (c : Composition (n + 1)) : List.Vector Bool n := ⟨word c, word_length c⟩

lemma split_word {n : ℕ} (c : Composition (n + 1)) :
    (word c).splitOn false = c.blocks.map (fun b => List.replicate (b - 1) true) := by
  unfold word
  apply List.splitOn_intercalate
  · intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨b, _, rfl⟩ := hl
    simp [List.mem_replicate]
  · simp [blocks_ne_nil c]

lemma toVec_inj {n : ℕ} : Function.Injective (toVec (n := n)) := by
  intro c d h
  have h1 : word c = word d := congrArg Subtype.val h
  have h2 := congrArg (fun w => (w.splitOn false).map (fun l => l.length + 1)) h1
  simp only [split_word, List.map_map] at h2
  apply Composition.ext
  have hc : ∀ e : Composition (n + 1),
      e.blocks.map ((fun l => l.length + 1) ∘ fun b => List.replicate (b - 1) true) = e.blocks := by
    intro e
    conv_rhs => rw [← List.map_id e.blocks]
    refine List.map_congr_left (fun b hb => ?_)
    have := e.blocks_pos hb
    simp; omega
  rw [← hc c, ← hc d]
  exact h2

lemma toVec_bij {n : ℕ} : Function.Bijective (toVec (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨toVec_inj, ?_⟩
  rw [composition_card, card_vector]
  simp

lemma largest_eq {n : ℕ} (c : Composition (n + 1)) :
    largestPart c = longestRun (toVec c).toList + 1 := by
  unfold largestPart longestRun
  have : (toVec c).toList = word c := rfl
  rw [this, split_word, List.map_map]
  rw [foldr_sub c.blocks (blocks_ne_nil c) (fun b hb => c.blocks_pos hb)]
  congr 2
  refine List.map_congr_left (fun b _ => ?_)
  simp

theorem sol : type_of% @OMA.S_oeis_a119706.main := by
  intro n _
  have h : A102712 (n + 1) = a n + 2 ^ n := by
    unfold A102712 a
    rw [Fintype.sum_bijective toVec toVec_bij largestPart (fun v => longestRun v.toList + 1)
      largest_eq]
    rw [Finset.sum_add_distrib]
    simp [card_vector]
  omega

end OMA.A119706

theorem OMA.solution : type_of% @OMA.S_oeis_a119706.main := OMA.A119706.sol
