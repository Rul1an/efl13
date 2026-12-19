module
public import EFL13.ShortEightCases.PackedSevenCheckpoint
public import EFL13.ShortEightCases.DenseCoverEight
public import EFL13.ShortEightCases.SearchAuditEight
@[expose] public section

namespace EFLShortEight
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packedMoveTable_checked : TableComplete packedMoveTable := by
  apply checkRow_sound
  decide +kernel

theorem packedTriangleTable_checked : TableCompleteFor packedTriangleTable (fun B => B.card = 3) := by
  intro i B ib card
  obtain ⟨m,hm,eq,valid⟩ := packedMoveTable_checked i B ib
  refine ⟨m,?_,eq,valid⟩
  have bound : i.val < packedMoveTable.size := by
    change i.val < 28
    exact i.isLt
  have bool : m.cost == 1 := by rw [valid.2.2.2.1,eq]; simp [excess,card]
  unfold packedTriangleTable
  rw [getElem!_pos _ _ (by simpa using bound),Array.getElem_map]
  apply List.mem_filter.mpr
  exact ⟨by simpa only [getElem!_pos packedMoveTable i.val bound] using hm,bool⟩

theorem packed_seven_edges : edgeSet initialEdgesSeven = edgesFromHoles 7 := by
  decide +kernel

theorem packed_seven_edge_count : (edgeSet initialEdgesSeven).card = 25 := by
  decide +kernel

private theorem target_count : (edgeSet sevenTriangleTarget).card = 18 := by
  decide +kernel

theorem fullSlotsBits_valid : fullSlotsBits.valid := by
  intro i
  simp [fullSlotsBits]

theorem fullSlotsBits_value : ∀ i : Label, fullSlotsBits.value i = 4 := by
  decide +kernel

private theorem seven_degree_zero : (incident (edgeSet initialEdgesSeven) 0).card = 4 := by
  decide +kernel

private theorem seven_degree_high : ∀ i : Label, 4 ≤ i.val →
    (incident (edgeSet initialEdgesSeven) i).card = 7 := by
  decide +kernel

private theorem target_points (e : Block) (he : e ∈ edgeSet sevenTriangleTarget) :
    ∃ i j : Label, 4 ≤ i.val ∧ j ≠ 0 ∧ i ≠ j ∧ e = {i,j} := by
  obtain ⟨k,km,rfl⟩ := mem_image.mp he
  have all : ∀ k : Fin 28, sevenTriangleTarget.testBit k.val = true →
      ∃ i j : Label, 4 ≤ i.val ∧ j ≠ 0 ∧ i ≠ j ∧ edgeOf k = {i,j} := by
    decide +kernel
  exact all k (mem_filter.mp km).2

/-- At the 25-edge equality boundary the six three-label blocks in hole
class 7 cover precisely the 18-edge target used by the packed checker. -/
theorem packed_seven_triangle_reduction (C : Blocks) (ex : ExactCover (edgeSet initialEdgesSeven) C)
    (cap : ∀ i, slots C i ≤ 4) (cost : (∑ B ∈ C, excess B) ≤ 6) :
    ExactCover (edgeSet sevenTriangleTarget) (largeBlocks C) ∧
      (∀ B ∈ largeBlocks C, B.card = 3) ∧ (largeBlocks C).card = 6 := by
  obtain ⟨sat,ranks,n6⟩ := twentyFive_saturation ex packed_seven_edge_count cap cost
  let L := largeBlocks C
  let V := L.biUnion blockEdges
  have rank3 (B : Block) (b : B ∈ L) : B.card = 3 := by
    obtain ⟨bc,h⟩ := mem_filter.mp b
    exact (ranks B bc).resolve_left (by omega)
  have no0 (B : Block) (hB : B ∈ L) : 0 ∉ B := by
    have e := (smallLargeDegrees ex ranks 0).1
    rw [seven_degree_zero,sat] at e
    intro m
    have b : 0 < slots L 0 := card_pos.mpr ⟨B,mem_filter.mpr ⟨hB,m⟩⟩
    change _ = _ + slots L 0 at e
    omega
  have highDegree (i : Label) (hi : 4 ≤ i.val) : (incident V i).card = 6 := by
    obtain ⟨a,b⟩ := smallLargeDegrees ex ranks i
    rw [seven_degree_high i hi,sat i] at a
    change 7 = 4 + slots L i at a
    change (incident V i).card = 2 * slots L i at b
    omega
  have highFull (i : Label) (hi : 4 ≤ i.val) {j : Label} (j0 : j ≠ 0) (ij : i ≠ j) :
      ({i,j} : Block) ∈ V := by
    let P := ((univ : Block).erase 0).erase i
    let R := P.image (fun j => ({i,j} : Block))
    have incl : incident V i ⊆ R := by
      intro A a
      obtain ⟨av,ai⟩ := mem_filter.mp a
      obtain ⟨B,b,ab⟩ := mem_biUnion.mp av
      obtain ⟨ab,ac⟩ := mem_powersetCard.mp ab
      obtain ⟨k,hk⟩ := card_eq_one.mp (show (A.erase i).card = 1 by rw [card_erase_of_mem ai,ac])
      have er : k ∈ A.erase i := hk ▸ mem_singleton_self k
      have kb : k ∈ B := ab (mem_of_mem_erase er)
      have k0 : k ≠ 0 := fun q => no0 B b (q ▸ kb)
      exact mem_image.mpr ⟨k,mem_erase.mpr ⟨ne_of_mem_erase er,mem_erase.mpr ⟨k0,mem_univ _⟩⟩,
        by rw [← insert_erase ai,hk]⟩
    have i0 : i ≠ 0 := by intro e; rw [e] at hi; exact (by decide : ¬ 4 ≤ (0 : Label).val) hi
    have p6 : P.card = 6 := by
      change (((univ : Block).erase 0).erase i).card = 6
      rw [card_erase_of_mem (mem_erase.mpr ⟨i0,mem_univ _⟩),card_erase_of_mem (mem_univ 0)]
      decide
    have eq := eq_of_subset_of_card_le incl
      (card_image_le.trans (p6.trans (highDegree i hi).symm).le)
    have hR : ({i,j} : Block) ∈ R :=
      mem_image.mpr ⟨j,mem_erase.mpr ⟨ij.symm,mem_erase.mpr ⟨j0,mem_univ _⟩⟩,rfl⟩
    exact (mem_filter.mp (eq.symm ▸ hR)).1
  have sub : edgeSet sevenTriangleTarget ⊆ V := by
    intro A a
    obtain ⟨i,j,hi,j0,ij,rfl⟩ := target_points A a
    exact highFull i hi j0 ij
  have v18 : V.card = 18 := by
    change ((largeBlocks C).biUnion blockEdges).card = 18
    rw [coverEdgeCount (largeCover ex),
      sum_congr rfl (fun B b => by rw [rank3 B b]),sum_const,nsmul_eq_mul,n6]
    decide
  have eq := eq_of_subset_of_card_le sub (v18.trans target_count.symm).le
  exact ⟨eq ▸ largeCover ex,rank3,n6⟩

/-- Checked production result: each full exact cover in normalized hole class 7
has one of the six encoded sets of large blocks. -/
theorem packed_seven_covers (C : Blocks) (ex : ExactCover (edgesFromHoles 7) C)
    (cap : ∀ i, slots C i ≤ 4) (cost : (∑ B ∈ C, excess B) ≤ 6) :
    ∃ code ∈ leafCodesSeven, largeBlocks C = largeSet code := by
  rw [← packed_seven_edges] at ex
  obtain ⟨core,rank,n6⟩ := packed_seven_triangle_reduction C ex cap cost
  have cap' (i : Label) : slots (largeBlocks C) i ≤ fullSlotsBits.value i := by
    rw [fullSlotsBits_value]
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (cap i)
  have cost' : (∑ B ∈ largeBlocks C, excess B) ≤ 6 := by
    rw [sum_congr rfl (fun B hB => by rw [excess,rank B hB]),sum_const,nsmul_eq_mul,n6]
    decide
  obtain ⟨code,ok,eq⟩ := packedCheck_completeFor packedTriangleTable leafBitsSeven (fun B => B.card = 3)
    packedTriangleTable_checked 18 sevenTriangleTarget (largeBlocks C) fullSlotsBits 6 0 target_count.le
    core rank fullSlotsBits_valid cap' cost' packed_seven_checkpoint
  have filter_eq : largeBlocks (largeBlocks C) = largeBlocks C :=
    filter_true_of_mem (fun B hB => (rank B hB).ge)
  exact ⟨code,(List.contains_iff_mem.mp ok),by simpa [largeSet_zero,filter_eq] using eq.symm⟩

end EFLShortEight
