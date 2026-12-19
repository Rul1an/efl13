module
public import EFL13.ShortEightCases.PackedSevenCoverage
public import EFL13.ShortEightCases.CatalogueTransportEight
public import EFL13.ShortEightCases.QuadRep09
@[expose] public section

namespace EFLShortEight
open Finset EFL13Geometry EFLShortQuadNine EFL13RankSixCatalogue

private theorem cover_subset_of_large {E : Edges} {C D : Blocks}
    (c : ExactCover E C) (d : ExactCover E D) (same : largeBlocks C = largeBlocks D) :
    C ⊆ D := by
  intro B b
  by_cases large : 3 ≤ B.card
  · have m : B ∈ largeBlocks C := mem_filter.mpr ⟨b,large⟩
    rw [same] at m
    exact (mem_filter.mp m).1
  · have small : B.card = 2 := by have := (c.sizes B b).1; omega
    have e : B ∈ E := c.spanning ▸ mem_biUnion.mpr
      ⟨B,b,mem_powersetCard.mpr ⟨subset_refl _,small⟩⟩
    obtain ⟨A,a,ab⟩ := mem_biUnion.mp (d.spanning.symm ▸ e)
    have sub := (mem_powersetCard.mp ab).1
    by_cases three : 3 ≤ A.card
    · have hA : A ∈ largeBlocks D := mem_filter.mpr ⟨a,three⟩
      have Ac := (mem_filter.mp (same.symm ▸ hA)).1
      have ne : B ≠ A := fun h => by rw [h] at small; omega
      exact (disjoint_left.mp (c.separate b Ac ne)
        (mem_powersetCard.mpr ⟨subset_refl _,small⟩) ab).elim
    · have bound : A.card ≤ B.card := by omega
      have eq := eq_of_subset_of_card_le sub bound
      exact eq.symm ▸ a

theorem exactCover_of_equal_large {E : Edges} {C D : Blocks}
    (c : ExactCover E C) (d : ExactCover E D) (same : largeBlocks C = largeBlocks D) :
    C = D := Subset.antisymm (cover_subset_of_large c d same) (cover_subset_of_large d c same.symm)

def sevenRepresentative : QuadRepresentative :=
  mkRepresentative QuadRep09Quads (by decide +kernel) QuadRep09AllTriples

def labelAt (ms : List Nat) (len : ms.length = 8) (i : Label) : Line :=
  line (ms.get ⟨i.val, by rw [len]; exact i.isLt⟩)

private noncomputable def labelOf (ms : List Nat) (len : ms.length = 8)
    (all : (univ.image (labelAt ms len)) = quads sevenRepresentative.family)
    (inj : Function.Injective (labelAt ms len)) : Label ≃ ↥(quads sevenRepresentative.family) :=
  Equiv.ofBijective
    (fun i => ⟨labelAt ms len i,by rw [← all]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => inj (congrArg Subtype.val h),fun L => by
      have m : L.val ∈ (univ : Finset Label).image (labelAt ms len) := by
        rw [all]
        exact L.property
      obtain ⟨i,_,e⟩ := mem_image.mp m
      exact ⟨i,Subtype.ext e⟩⟩

private def labelMasks0 : List Nat := [960, 3105, 5138, 6156, 75, 149, 294, 568]
private theorem labelLength0 : labelMasks0.length = 8 := rfl
private noncomputable def labelSeven0 : Label ≃ ↥(quads sevenRepresentative.family) :=
  labelOf labelMasks0 labelLength0 (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem labelSeven_ok0 :
    openEdges labelSeven0 = edgesFromHoles 7 ∧
    largeBlocks (dualBlocks labelSeven0) = largeSet 0x4000000100100000000000100001000000004000000000000 := by decide +kernel

private def labelMasks1 : List Nat := [960, 3105, 5138, 6156, 75, 149, 568, 294]
private theorem labelLength1 : labelMasks1.length = 8 := rfl
private noncomputable def labelSeven1 : Label ≃ ↥(quads sevenRepresentative.family) :=
  labelOf labelMasks1 labelLength1 (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem labelSeven_ok1 :
    openEdges labelSeven1 = edgesFromHoles 7 ∧
    largeBlocks (dualBlocks labelSeven1) = largeSet 0x4000001000010000000000010010000000004000000000000 := by decide +kernel

private def labelMasks2 : List Nat := [960, 3105, 5138, 6156, 75, 294, 149, 568]
private theorem labelLength2 : labelMasks2.length = 8 := rfl
private noncomputable def labelSeven2 : Label ≃ ↥(quads sevenRepresentative.family) :=
  labelOf labelMasks2 labelLength2 (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem labelSeven_ok2 :
    openEdges labelSeven2 = edgesFromHoles 7 ∧
    largeBlocks (dualBlocks labelSeven2) = largeSet 0x10000000040100000000000100000400000010000000000000 := by decide +kernel

private def labelMasks3 : List Nat := [960, 3105, 5138, 6156, 75, 294, 568, 149]
private theorem labelLength3 : labelMasks3.length = 8 := rfl
private noncomputable def labelSeven3 : Label ≃ ↥(quads sevenRepresentative.family) :=
  labelOf labelMasks3 labelLength3 (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem labelSeven_ok3 :
    openEdges labelSeven3 = edgesFromHoles 7 ∧
    largeBlocks (dualBlocks labelSeven3) = largeSet 0x10000001000004000000000004010000000010000000000000 := by decide +kernel

private def labelMasks4 : List Nat := [960, 3105, 5138, 6156, 75, 568, 149, 294]
private theorem labelLength4 : labelMasks4.length = 8 := rfl
private noncomputable def labelSeven4 : Label ≃ ↥(quads sevenRepresentative.family) :=
  labelOf labelMasks4 labelLength4 (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem labelSeven_ok4 :
    openEdges labelSeven4 = edgesFromHoles 7 ∧
    largeBlocks (dualBlocks labelSeven4) = largeSet 0x100000000040010000000000010000400000100000000000000 := by decide +kernel

private def labelMasks5 : List Nat := [960, 3105, 5138, 6156, 75, 568, 294, 149]
private theorem labelLength5 : labelMasks5.length = 8 := rfl
private noncomputable def labelSeven5 : Label ≃ ↥(quads sevenRepresentative.family) :=
  labelOf labelMasks5 labelLength5 (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem labelSeven_ok5 :
    openEdges labelSeven5 = edgesFromHoles 7 ∧
    largeBlocks (dualBlocks labelSeven5) = largeSet 0x100000000100004000000000004001000000100000000000000 := by decide +kernel

theorem seven_orbits_checked (code : Nat) (h : code ∈ leafCodesSeven) :
    ∃ r : Label ≃ ↥(quads sevenRepresentative.family),
      openEdges r = edgesFromHoles 7 ∧ largeBlocks (dualBlocks r) = largeSet code := by
  simp only [leafCodesSeven,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨labelSeven0,labelSeven_ok0⟩
  · exact ⟨labelSeven1,labelSeven_ok1⟩
  · exact ⟨labelSeven2,labelSeven_ok2⟩
  · exact ⟨labelSeven3,labelSeven_ok3⟩
  · exact ⟨labelSeven4,labelSeven_ok4⟩
  · exact ⟨labelSeven5,labelSeven_ok5⟩

/-- The entire m36 profile in normalized hole class 7 has a 13-coloring. -/
theorem m36_holes_seven_colorable {Q : Family} (rk : kindsWithTriple Q) (lin : Linear Q)
    (cov : Covers Q) (t1 : count Q 3 = 1) (l : Label ≃ ↥(quads Q))
    (h : openEdges l = edgesFromHoles 7) : EFL13Completion.Colorable Q := by
  obtain ⟨ex,cap⟩ := geometric_exact_cover rk lin cov l
  obtain ⟨_,cost⟩ := geometric_budget rk lin cov l
  rw [h,← packed_seven_edges,packed_seven_edge_count] at cost
  rw [h] at ex
  obtain ⟨code,listed,large⟩ := packed_seven_covers (dualBlocks l) ex cap cost
  obtain ⟨r,er,lr⟩ := seven_orbits_checked code listed
  have rex : ExactCover (edgesFromHoles 7) (dualBlocks r) := by
    constructor
    · rw [← er]
      ext e
      simp only [dualBlocks,openEdges,blockEdges,mem_biUnion,mem_filter,mem_image,mem_univ,
        true_and,mem_powersetCard,subset_univ]
      constructor
      · rintro ⟨B,⟨⟨x,rfl⟩,_⟩,sub,sz⟩
        exact ⟨sz,x,sub⟩
      · rintro ⟨sz,x,sub⟩
        exact ⟨dualBlock r x,⟨⟨x,rfl⟩,sz ▸ card_le_card sub⟩,sub,sz⟩
    · intro A a B b ne
      apply disjoint_left.mpr
      intro e ea eb
      obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp a).1
      obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp b).1
      exact ne (congrArg (dualBlock r) (dual_block_pair_unique sevenRepresentative.linear r
        (mem_powersetCard.mp ea).2 (mem_powersetCard.mp ea).1 (mem_powersetCard.mp eb).1))
    · intro B b
      refine ⟨(mem_filter.mp b).2,?_⟩
      obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp b).1
      -- This bound is a concrete property of each stored normalized label map.
      have same : 4 ≤ (dualBlock r x).card → (dualBlock r x).card = 4 := by
        -- A label-pattern of size at least four would occur among the large codes.
        intro four
        have m : dualBlock r x ∈ largeBlocks (dualBlocks r) := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,by omega⟩,by omega⟩
        have c : leafCodesSeven.all (fun z => decide (∀ A ∈ largeSet z, A.card = 3)) = true := by
          decide +kernel
        rw [lr] at m
        have cs : ∀ A ∈ largeSet code, A.card = 3 :=
          of_decide_eq_true (List.all_eq_true.mp c code listed)
        have sz := cs _ m
        omega
      by_cases good : 4 ≤ (dualBlock r x).card
      · exact (same good).le
      · omega
  have eq := exactCover_of_equal_large ex rex (large.trans lr.symm)
  exact color_of_quad_representative rk lin sevenRepresentative.linear t1 l r eq sevenRepresentative.triples

end EFLShortEight
