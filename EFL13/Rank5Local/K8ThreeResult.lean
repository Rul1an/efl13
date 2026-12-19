module
public import EFL13.Rank5Local.K8ThreeGeometry
public import EFL13.Rank5Local.K8ThreeTable
@[expose] public section
set_option linter.unusedVariables false

namespace EFLK8ThreeResult
open Finset LL EFLMask EFLK8Rows EFLK8Rows.Encode EFLK8Rows.Matchings EFLK8Transport
  EFLK8Packing EFLK8ThreeTable EFLK8ThreeUnused EFL13RankSixCatalogue EFL13Rank5 EFLK8Star

private theorem move_zero (p : Nat) : moveWord p 0 = 0 := by
  have empty : decode 28 0 = ∅ := by decide
  simp [moveWord,empty,mask]

theorem packed_colour (a b : Nat) (ba : a < 2^28) (bb : b < 2^28)
    (ca : (decode 28 a).card = 4) (cb : (decode 28 b).card = 4)
    (dis : Disjoint (decode 28 a) (decode 28 b))
    (ma : ∀ i ∈ decode 28 a, ∀ j ∈ decode 28 a, i ≠ j → Disjoint (block i) (block j))
    (mb : ∀ i ∈ decode 28 b, ∀ j ∈ decode 28 b, i ≠ j → Disjoint (block i) (block j)) :
    EFL13Completion.Colorable (EFLK8Packing.family [0,0,a,b]) := by
  obtain ⟨p,inj,hp⟩ := first_route _ (complete (fun i _ => List.mem_finRange i) ma) ca
  rw [mask_decode ba] at hp
  let A := packed p inj
  let B := (decode 28 b).image (edgeAt p)
  have ei : Function.Injective (edgeAt p) := A.edge.injective
  have size : B.card = 4 := (card_image_of_injective _ ei).trans cb
  have mem : B ∈ catalogue := by
    apply complete (fun i _ => List.mem_finRange i)
    intro i hi j hj ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    change Disjoint (block (A.edge u)) (block (A.edge v))
    rw [← A.exteriorEdge,← A.exteriorEdge]
    exact (Finset.disjoint_map _).mpr (mb u hu v hv (fun eq => ne (congrArg _ eq)))
  have sep : Disjoint (decode 28 root) B := by
    rw [← hp,moveWord,decode_mask]
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,eq⟩ := mem_image.mp hj
    exact disjoint_left.mp dis hu (ei eq ▸ hv)
  obtain ⟨q,qi,qr,qb⟩ := second_route B mem size sep
  change moveWord q (moveWord p b) ∈ targets at qb
  apply EFLK8Light.colour_of_move p inj rfl
  simp only [move,List.map_cons,List.map_nil,move_zero,hp]
  apply EFLK8Light.colour_of_move q qi rfl
  simp only [move,List.map_cons,List.map_nil,move_zero,qr]
  simp only [targets,List.mem_cons,List.mem_nil_iff,or_false] at qb
  rcases qb with h|h
  · rw [h]; exact colI'
  · rw [h]; exact colII'

theorem three_unused (g : Space F) (hl : L ∈ F) (five : L.card = 5)
    (pairs : pairSystem F L) (three : 3 ≤ (L.filter (fun a => r F L a = 0)).card)
    (limit : F.card ≤ 54) : EFL13Completion.Colorable F := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (L.filter (fun a => r F L a = 0)).card by omega)
  obtain ⟨q,a,b,iso,ba,bb,ca,cb,dis,ma,mb⟩ := threeUnusedShape g hl five pairs u
    (mem_filter.mp hu).1 (mem_filter.mp hu).2 three limit
  apply colorable_of_permFamily q
  exact iso ▸ packed_colour a b ba bb ca cb dis ma mb

end EFLK8ThreeResult
