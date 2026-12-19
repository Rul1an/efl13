module
public import EFL13.CatalogResult
public import EFL13.SixResult
@[expose] public section

namespace EFL66
open Finset
open EFLPairs (Proper)
open EFL13Geometry (Linear Covers count)
open EFLPairs.Exact13 (Shape excess excess_count longLines)

private theorem cap_five (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 66) :
    ∀ L ∈ F, 2 ≤ L.card ∧ L.card ≤ 5 := by
  intro L hl
  refine ⟨size L hl,?_⟩
  have total := excess_count F size linear cover
  have term : excess L ≤ ∑ a ∈ F, excess a := single_le_sum (f := excess) (by intros; omega) hl
  by_contra! h
  have large := Nat.choose_le_choose 2 (show 6 ≤ L.card by omega)
  change 15 ≤ L.card.choose 2 at large
  change L.card.choose 2 - 1 ≤ ∑ a ∈ F, excess a at term
  omega

theorem shape_66 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 66) :
    Shape F 6 0 0 ∨ Shape F 1 2 0 := by
  have listed := EFL13Geometry.listed F size linear cover
  rw [m] at listed
  change EFL13Geometry.counts F ∈ EFL13Profiles.enumerate EFL13Profiles.costs 12 at listed
  have profiles : EFL13Profiles.enumerate EFL13Profiles.costs 12 =
      [[1,2,0,0,0,0,0,0,0,0,0],[6,0,0,0,0,0,0,0,0,0,0]] := by decide +kernel
  rw [profiles] at listed
  simp only [EFL13Geometry.counts,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,and_true] at listed
  have cap := cap_five F size linear cover m
  rcases listed with ⟨ht,hq,hf,_⟩ | ⟨ht,hq,hf,_⟩
  · exact Or.inr ⟨ht,hq,hf,cap⟩
  · exact Or.inl ⟨ht,hq,hf,cap⟩

private theorem no_length {F : Family} {L : Line} {k : ℕ}
    (empty : count F k = 0) (hl : L ∈ F) : L.card ≠ k := by
  intro eq
  have pos : 0 < (F.filter fun x => x.card = k).card := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,eq⟩⟩
  change (F.filter fun x => x.card = k).card = 0 at empty
  omega

/-- All complete thirteen-point linear spaces with 66 lines are thirteen-colourable. -/
theorem color_66 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 66) : ∃ c, Proper F c := by
  rcases shape_66 F size linear cover m with ⟨_,hq,hf,cap⟩ | ⟨ht,hq,hf,cap⟩
  · apply rank_three_66 F size linear cover m
    intro L hl
    have hi := (cap L hl).2
    have nq := no_length hq hl
    have nf := no_length hf hl
    omega
  · apply EFLThree.Catalog.color_at_most_three F size linear
    let T := F.filter fun L => L.card = 3
    let Q := F.filter fun L => L.card = 4
    have sub : longLines F ⊆ T ∪ Q := by
      intro L hl
      obtain ⟨hF,big⟩ := mem_filter.mp hl
      have high := (cap L hF).2
      have notFive := no_length hf hF
      rcases (show L.card = 3 ∨ L.card = 4 by omega) with three | four
      · exact mem_union_left _ (mem_filter.mpr ⟨hF,three⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hF,four⟩)
    have bound := card_le_card sub
    have union := card_union_le T Q
    change T.card = 1 at ht
    change Q.card = 2 at hq
    omega

#check @color_66
end EFL66
