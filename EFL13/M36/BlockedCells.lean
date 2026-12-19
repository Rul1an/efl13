module
public import EFL13.M34.Spokes
public import EFL13.M36.HallBudget
public import EFL13.M34Double.TwoGeometry
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap

def cells (G : Family) (c : EFL13Geometry.Line → Nat) (U : EFL13Geometry.Line) (B : Finset Nat) :=
  (U ×ˢ B).filter (fun p => p.2 ∈ atColors G c p.1)

theorem mem_cell {G : Family} {c : EFL13Geometry.Line → Nat} {U : EFL13Geometry.Line}
    {B : Finset Nat} {p : Fin 13 × Nat} :
    p ∈ cells G c U B ↔ p.1 ∈ U ∧ p.2 ∈ B ∧ ∃ L ∈ G, p.1 ∈ L ∧ c L = p.2 := by
  simp only [cells,mem_filter,mem_product,atColors,mem_image,mem_thru]
  grind

/-- Count blocked (leaf,colour) cells by the witnesses among the triples. -/
theorem cells_le_inc (G : Family) (c : EFL13Geometry.Line → Nat) (U : EFL13Geometry.Line)
    (B : Finset Nat) : (cells G c U B).card ≤ incidences (G.filter (c · ∈ B)) U := by
  let S := G.filter (c · ∈ B)
  let f (L : EFL13Geometry.Line) := (L ∩ U) ×ˢ ({c L} : Finset Nat)
  have incl : cells G c U B ⊆ S.biUnion f := by
    intro p hp
    obtain ⟨yu,kb,L,l,yl,eq⟩ := mem_cell.mp hp
    exact mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨l,eq ▸ kb⟩,
      mem_product.mpr ⟨mem_inter.mpr ⟨yl,yu⟩,mem_singleton.mpr eq.symm⟩⟩
  have b := (card_le_card incl).trans (card_biUnion_le)
  simpa only [f,card_product,card_singleton,mul_one,incidences] using b

theorem cells_le_by_point (G : Family) (c : EFL13Geometry.Line → Nat) (U : EFL13Geometry.Line)
    (B : Finset Nat) : (cells G c U B).card ≤ ∑ y ∈ U, min B.card (thru G y).card := by
  let f (y : Fin 13) := ({y} : Finset (Fin 13)) ×ˢ (B ∩ atColors G c y)
  have incl : cells G c U B ⊆ U.biUnion f := by
    intro p hp
    obtain ⟨yu,kb,L,l,yl,eq⟩ := mem_cell.mp hp
    exact mem_biUnion.mpr ⟨p.1,yu,mem_product.mpr ⟨mem_singleton_self _,mem_inter.mpr
      ⟨kb,mem_image.mpr ⟨L,mem_thru.mpr ⟨l,yl⟩,eq⟩⟩⟩⟩
  apply ((card_le_card incl).trans card_biUnion_le).trans
  apply sum_le_sum
  intro y _
  simp only [f,card_product,card_singleton,one_mul]
  exact le_min (card_le_card inter_subset_left) ((card_le_card inter_subset_right).trans card_image_le)

def oldNeighbours (G : Family) (U : EFL13Geometry.Line) := U.biUnion (around G)

theorem cells_le_by_neighbour (G : Family) (gp : PairGraph G) (c : EFL13Geometry.Line → Nat)
    (valid : Valid G c) (U : EFL13Geometry.Line) (B : Finset Nat) :
    (cells G c U B).card ≤ B.card * (oldNeighbours G U).card := by
  rw [← card_product]
  apply countVia _ (B ×ˢ oldNeighbours G U) (fun p q => q.1 = p.2 ∧ q.2 ≠ p.1 ∧
    ({p.1,q.2} : EFL13Geometry.Line) ∈ G ∧ c {p.1,q.2} = p.2)
  · intro p h
    obtain ⟨yu,kb,L,l,yl,eq⟩ := mem_cell.mp h
    obtain ⟨z,ne,rfl⟩ := EFL13M34Double.pair_places (gp L l) yl
    exact ⟨(p.2,z),mem_product.mpr ⟨kb,mem_biUnion.mpr ⟨_,yu,mem_filter.mpr ⟨mem_univ _,ne,l⟩⟩⟩,rfl,ne,l,eq⟩
  · intro p hp r hr q hq h₁ h₂
    obtain ⟨a,ny,l,cl⟩ := h₁
    obtain ⟨b,nz,m,cm⟩ := h₂
    have same : ({p.1,q.2} : EFL13Geometry.Line) = {r.1,q.2} := by
      by_contra ne
      apply valid.2 _ l _ m ne ⟨q.2,mem_inter.mpr ⟨by simp,by simp⟩⟩
      exact cl.trans (a.symm.trans (b.trans cm.symm))
    have mem : p.1 ∈ ({r.1,q.2} : EFL13Geometry.Line) := same ▸ mem_insert_self _ _
    exact Prod.ext ((mem_insert.mp mem).resolve_right (fun h => ny (mem_singleton.mp h).symm)) (a.symm.trans b)
end EFLM36Star
