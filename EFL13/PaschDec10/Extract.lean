module
public import EFL13.PaschDec10.ExtractOrder
public import EFL13.PaschDec10.Partners
@[expose] public section

namespace EFLPasch
open Finset EFL13Geometry EFLMask

theorem of_local_pasch {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (e : Equiv.Perm (Fin 13)) (S : Finset LocalLine) (anc : LocalLine → Option (Fin 5))
    (pasch : ExtractPaschK7 S anc) (anchor : anchorLine.map e.toEmbedding ∈ Q)
    (placed : ∀ M ∈ S, (extractLine M (anc M)).map e.toEmbedding ∈ Q) :
    EFL13Completion.Colorable Q := by
  classical
  obtain ⟨a,pairCount,tripleCount,common⟩ := pasch
  let T := S.filter (fun M => M.card = 3)
  obtain ⟨V₀,k,attached⟩ := orderFour T tripleCount (fun M => (anc M).isSome)
  let V (i : Fin 4) : LocalLine := (V₀ i).val
  have vS (i : Fin 4) : V i ∈ S := (mem_filter.mp (V₀ i).property).1
  have v3 (i : Fin 4) : (V i).card = 3 := (mem_filter.mp (V₀ i).property).2
  have vinj : Function.Injective V := fun i j h => V₀.injective (Subtype.ext h)
  have l := local_linear e lin S anc placed
  obtain ⟨s,normal⟩ := ordered_tetrahedron V v3
    (fun i j ne => l _ (vS i) _ (vS j) (fun h => ne (vinj h)))
  have st : ∀ i, shapeTriple i = stdTriple i := by decide
  have sp : ∀ j, shapePair j = stdPair j := by decide
  let P (j : Fin 3) : LocalLine := (shapePair j).map s.toEmbedding
  have pS (j : Fin 3) : P j ∈ S := by
    change (shapePair j).map s.toEmbedding ∈ S
    rw [sp]
    exact partners_of_tetrahedron S s l pairCount (fun i => (normal i).symm ▸ vS i) j
  have p2 (j : Fin 3) : (P j).card = 2 := by
    have p : ∀ i, (shapePair i).card = 2 := by decide
    rw [card_map,p]
  have viable (i : Fin 4) : ((V i) ∩ P 0).Nonempty := by
    have v : ∀ x : Fin 4, (shapeTriple x ∩ shapePair 0).Nonempty := by decide
    rw [← normal i,← st]
    change ((shapeTriple i).map s.toEmbedding ∩ (shapePair 0).map s.toEmbedding).Nonempty
    rw [← map_inter]
    exact (v i).map
  have triplesMeet : ∀ i j : Fin 4, (V i ∩ V j).Nonempty := by
    intro i j
    have m : ∀ x y : Fin 4, (shapeTriple x ∩ shapeTriple y).Nonempty := by decide
    rw [← normal i,← normal j,← st,← st,← map_inter]
    exact (m i j).map
  have distinct (i j : Fin 4) (b : Fin 5) (hi : anc (V i) = some b)
      (hj : anc (V j) = some b) : i = j := by
    by_contra n
    exact local_distinct_anchors e lin S anc placed (vS i) (vS j)
      (fun q => n (vinj q)) (triplesMeet i j) hi hj
  have away (i : Fin 4) : anc (V i) ≠ some a := by
    intro hi
    have ne : V i ≠ P 0 := by
      intro q
      have m := v3 i
      rw [q,p2] at m
      contradiction
    exact local_distinct_anchors e lin S anc placed (vS i) (pS 0) ne (viable i)
      hi (common _ (pS 0) (p2 0))
  obtain ⟨r,r0,rV⟩ := extendAnchors a (fun i => anc (V i)) distinct away
  have relabelled (i : Fin 4) :
      (if i.val < k.val then some i.succ else none).map r = anc (V i) := by
    cases ha : anc (V i) with
    | none =>
      have lo : ¬ i.val < k.val := fun h => by
        have b := (attached i).mpr h
        simp [V,ha] at b
      simp [lo]
    | some j =>
      have hi : i.val < k.val := (attached i).mp (by change (anc (V i)).isSome; simp [ha])
      simp [hi,rV i j ha]
  let E := (blockPerm r s).trans e
  apply of_embedded_pasch size lin k E
  intro m mm
  have dmem : decode 13 m ∈ shapeFamily k := by
    rw [← shapeFamily_spec]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,mm,rfl⟩)
  have applyMap (L : Line) : L.map E.toEmbedding =
      (L.map (blockPerm r s).toEmbedding).map e.toEmbedding := by rw [map_map]; rfl
  rw [applyMap]
  rcases mem_insert.mp dmem with root | rest
  · rw [root,anchorLine_perm]
    exact anchor
  · rcases mem_union.mp rest with pairs | triples
    · obtain ⟨j,_,hj⟩ := mem_image.mp pairs
      rw [← hj,shapeLinePair,extractLine_blockPerm]
      change (extractLine (P j) (some (r 0))).map e.toEmbedding ∈ Q
      rw [r0,← common _ (pS j) (p2 j)]
      exact placed _ (pS j)
    · obtain ⟨i,_,hi⟩ := mem_image.mp triples
      rw [← hi,shapeLineTriple,extractLine_blockPerm,relabelled,st,normal]
      exact placed _ (vS i)

end EFLPasch
