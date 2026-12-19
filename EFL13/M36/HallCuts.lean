module
public import EFL13.M36.BlockedCells
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap

def pastBudget (G : Family) (U : EFL13Geometry.Line) (b : Nat) :=
  min (∑ y ∈ U, min b (thru G y).card) (b*(oldNeighbours G U).card)

def requiredInc (G : Family) (U : EFL13Geometry.Line) (b : Nat) :=
  U.card*b - pastBudget G U b

theorem necessary_cuts {Q G : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3)
    {c : EFL13Geometry.Line → Nat} (paired : PairFib (T Q) c)
    (gp : PairGraph G) (vc : Valid G c) (U : EFL13Geometry.Line) (B : Finset Nat)
    (blocked : ∀ y ∈ U, ∀ k ∈ B, k ∈ atColors (T Q ∪ G) c y) :
    let need := requiredInc G U B.card
    let room := (U.powersetCard 2 \ P Q).card
    need ≤ 6*B.card ∧ need ≤ room+2*B.card ∧ 2*need ≤ room+6*B.card := by
  let S := (T Q).filter (fun L => c L ∈ B)
  have incl : U ×ˢ B ⊆ cells (T Q) c U B ∪ cells G c U B := by
    intro p hp
    obtain ⟨yu,kb⟩ := mem_product.mp hp
    obtain ⟨L,l,eq⟩ := mem_image.mp (blocked _ yu _ kb)
    obtain ⟨l,yl⟩ := mem_thru.mp l
    rcases mem_union.mp l with t | v
    · exact mem_union_left _ (mem_cell.mpr ⟨yu,kb,L,t,yl,eq⟩)
    · exact mem_union_right _ (mem_cell.mpr ⟨yu,kb,L,v,yl,eq⟩)
  have cellcount := (card_le_card incl).trans (card_union_le _ _)
  rw [card_product] at cellcount
  have tr := cells_le_inc (T Q) c U B
  have pr : (cells G c U B).card ≤ pastBudget G U B.card :=
    le_min (cells_le_by_point _ _ _ _) (cells_le_by_neighbour _ gp _ vc _ _)
  have cut := incidence_budget (S := S) g (filter_subset _ _) rk U (short_color_classes paired B)
  change incidences S U ≤ _ ∧ incidences S U ≤ _ ∧ 2*incidences S U ≤ _ at cut
  change (cells (T Q) c U B).card ≤ incidences S U at tr
  dsimp only [requiredInc]
  omega

/-- At each leaf all the blocked colours avoid the colours already present at the row centre. -/
theorem point_cut {F : Family} {c : EFL13Geometry.Line → Nat} {x y : Fin 13} {B : Finset Nat}
    (outside : Disjoint B (atColors F c x)) (blocked : B ⊆ atColors F c y) :
    B.card + (atColors F c x ∩ atColors F c y).card ≤ (thru F y).card := by
  let D := atColors F c x ∩ atColors F c y
  have dj : Disjoint B D := outside.mono_right inter_subset_left
  have sub : B ∪ D ⊆ atColors F c y := union_subset blocked inter_subset_right
  have b := (card_le_card sub).trans card_image_le
  rwa [card_union_of_disjoint dj] at b

end EFLM36Star
