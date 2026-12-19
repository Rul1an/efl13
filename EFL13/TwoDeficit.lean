module
public import EFL13.EdgeCounts
@[expose] public section

namespace EFLPairs.Exact13
open Finset
open EFL13Geometry (Linear Covers)

def longLines (F : Family 13) := F.filter fun L => 3 ≤ L.card

/-- All proof obligations supplied to the two-anchor colouring theorem are explicit. -/
def TwoAnchorInput : Prop :=
  ∀ F : Family 13, (∀ L ∈ F, 2 ≤ L.card) → Linear F → Covers F →
    (longLines F).card ≤ 2 → ∃ c, Proper F c

private theorem floor_three (L : Line 13) (h : 3 ≤ L.card) : 2 ≤ excess L := by
  have hc := Nat.choose_le_choose 2 h
  change 3 ≤ L.card.choose 2 at hc
  unfold excess
  omega

private theorem floor_four (L : Line 13) (h : 4 ≤ L.card) : 5 ≤ excess L := by
  have hc := Nat.choose_le_choose 2 h
  change 6 ≤ L.card.choose 2 at hc
  unfold excess
  omega

private theorem base_cost (S : Family 13) (hs : ∀ L ∈ S, 3 ≤ L.card) :
    2*S.card ≤ ∑ L ∈ S, excess L := by
  have h := sum_le_sum (f := fun _ => 2) (g := excess) (fun L hl => floor_three L (hs L hl))
  simpa [Nat.mul_comm] using h

private theorem long_cost (F : Family 13) :
    ∑ L ∈ longLines F, excess L ≤ ∑ L ∈ F, excess L :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)

theorem at_most_two_74 (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 74) : (longLines F).card ≤ 2 := by
  have count := excess_count F size linear cover
  have low := base_cost (longLines F) (fun _ hl => (mem_filter.mp hl).2)
  have high := long_cost F
  omega

theorem at_most_two_71 (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 71) : (longLines F).card ≤ 2 := by
  have count := excess_count F size linear cover
  obtain ⟨A,ha,big⟩ : ∃ A ∈ F, 4 ≤ A.card := by
    by_contra! h
    have eq : (∑ L ∈ F, excess L) = ∑ L ∈ F, 2 * (if L.card = 3 then 1 else 0) := by
      apply sum_congr rfl
      intro L hl
      have low := size L hl
      have high := h L hl
      rcases (show L.card=2 ∨ L.card=3 by omega) with two | three
      · rw [excess,two]; decide
      · rw [excess,three]; decide
    rw [← mul_sum] at eq
    omega
  have hA : A ∈ longLines F := mem_filter.mpr ⟨ha, by omega⟩
  have rest := base_cost ((longLines F).erase A)
    (fun _ hl => (mem_filter.mp (mem_of_mem_erase hl)).2)
  have restore := sum_erase_add (longLines F) excess hA
  have card := card_erase_add_one hA
  have anchor := floor_four A big
  have high := long_cost F
  omega

theorem colour_71_74 (input : TwoAnchorInput) (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 71 ∨ F.card = 74) :
    ∃ c, Proper F c := by
  apply input F size linear cover
  rcases m with m | m
  · exact at_most_two_71 F size linear cover m
  · exact at_most_two_74 F size linear cover m

theorem colour_top_band (input : TwoAnchorInput) (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 71 ∨ 73 ≤ F.card) :
    ∃ c, Proper F c := by
  rcases m with m | m
  · exact colour_71_74 input F size linear cover (Or.inl m)
  · rcases (show F.card=73 ∨ F.card=74 ∨ 75≤F.card by omega) with h | h | h
    · exact colour_at_73 F size linear cover h
    · exact colour_71_74 input F size linear cover (Or.inr h)
    · exact colour_from_75 F size linear cover h

end EFLPairs.Exact13
