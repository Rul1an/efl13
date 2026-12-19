module
public import EFL13.F2Q0.CoverMaskBridge
public import EFL13.F2Q0.LookupMasks
@[expose] public section

namespace EFLF2Q0
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_00 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph (∅ : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_01 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({0} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_02 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({1} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_03 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({2} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_04 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({3} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_05 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({0,1} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_06 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({0,2} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_07 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({0,3} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_08 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({1,2} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_09 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({1,3} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_10 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({2,3} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_11 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({0,1,2} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_12 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({0,1,3} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_13 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({0,2,3} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_14 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({1,2,3} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem matching_mask_row_15 : ∀ p : Equiv.Perm Coord,
    cellMask (matchingGraph ({0,1,2,3} : Finset Coord) p) ∈ matchingMasks := by
  decide +kernel

private theorem all_rows (r : Finset Coord) :
    r ∈ ([∅,{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}] : List (Finset Coord)) := by
  have eq : ([∅,{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}] : List (Finset Coord)).toFinset =
      (univ : Finset Coord).powerset := by decide +kernel
  apply List.mem_toFinset.mp
  rw [eq]
  exact mem_powerset.mpr (subset_univ r)

theorem matchingMasks_cover : derivedMatchingMasks ⊆ matchingMasks.toFinset := by
  intro m hm
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hm
  obtain ⟨z,_,rfl⟩ := mem_image.mp hS
  rcases z with ⟨r,p⟩
  apply List.mem_toFinset.mpr
  have hr := all_rows r
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact matching_mask_row_00 p
  · exact matching_mask_row_01 p
  · exact matching_mask_row_02 p
  · exact matching_mask_row_03 p
  · exact matching_mask_row_04 p
  · exact matching_mask_row_05 p
  · exact matching_mask_row_06 p
  · exact matching_mask_row_07 p
  · exact matching_mask_row_08 p
  · exact matching_mask_row_09 p
  · exact matching_mask_row_10 p
  · exact matching_mask_row_11 p
  · exact matching_mask_row_12 p
  · exact matching_mask_row_13 p
  · exact matching_mask_row_14 p
  · exact matching_mask_row_15 p

theorem cellMask_degree (S : Finset Cell) : (cellMask S).bitIndices.length = S.card := by
  have eq : (cellMask S).bitIndices.toFinset = (S.map cellCode.toEmbedding).map Fin.valEmbedding := by
    ext i
    simp only [cellMask,List.mem_toFinset,Nat.mem_bitIndices,EFLMask.testBit_mask]
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup,eq,card_map,card_map]

theorem lookupDiag_agrees : ∀ k : Fin 5, cellMask (diag k.val) = lookupDiag k.val := by
  decide +kernel

theorem normalized_lookupDiag {T : Finset Ticket} {d : Nat} (hd : d ≤ 4)
    (diag0 : layer T 0 = diag d) : layerMask T 0 = lookupDiag d :=
  (layerMask_diag diag0).trans (lookupDiag_agrees ⟨d,by omega⟩)

theorem normalized_mem_lookupOptions {T : Finset Ticket} (h : MaximalLatin T) {d : Nat}
    (hd : d ≤ 4) (diag0 : layer T 0 = diag d)
    {s : Coord} (ne : s ≠ 0) (hs : (layer T s).card ≤ d) :
    layerMask T s ∈ lookupOptions d := by
  rw [lookupOptions,List.mem_filter]
  refine ⟨List.mem_toFinset.mp (matchingMasks_cover (layerMask_derivedMatchingMasks h.1 s)),?_⟩
  have deg : (layerMask T s).bitIndices.length ≤ d := (cellMask_degree (layer T s)).trans_le hs
  have apart := layerMask_and_eq_zero h.1 ne
  rw [normalized_lookupDiag hd diag0] at apart
  simp [maximal_layerMask_ne_zero h s,deg,apart]

end EFLF2Q0
