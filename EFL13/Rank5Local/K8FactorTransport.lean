module
public import EFL13.Rank5Local.K8ThreeTable
public import EFL13.Rank5Local.K8LineCount
@[expose] public section

namespace EFLK8FactorTransport
open Finset EFLK8Rows EFLK8Rows.Encode EFLK8Rows.Matchings EFLK8Transport EFLK8LineCount EFLMask

theorem endpoints (A : Action) (i : Idx) (x : X) : A.vertex x ∈ ends (A.edge i) ↔ x ∈ ends i := by
  simp only [ends,mem_filter,mem_univ,true_and,← A.exteriorPt,← A.exteriorEdge]
  exact Finset.mem_map' _

/-- A chosen free factor may always be moved to 04,15,26,37, preserving point-edge incidences. -/
theorem normalize (M : Matching) (card : M.card=4)
    (apart : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (ends i) (ends j)) :
    ∃ (e : Equiv.Perm Idx) (v : Equiv.Perm X),
      M.image e = {3,10,16,21} ∧ ∀ i x, v x ∈ ends (e i) ↔ x ∈ ends i := by
  have ab : ∀ i j, Disjoint (ends i) (ends j) ↔ Disjoint (block i) (block j) := by decide +kernel
  obtain ⟨p,h,root⟩ := EFLK8ThreeTable.first_route M
    (complete (fun i _ => List.mem_finRange i) (fun i hi j hj ne => (ab i j).mp (apart i hi j hj ne))) card
  let A := packed p h
  have inject : Function.Injective (vertexAt 15673952) := by decide +kernel
  let B := packed 15673952 inject
  have first : M.image A.edge = decode 28 EFLK8ThreeTable.root := by
    change M.image (edgeAt p) = decode 28 EFLK8ThreeTable.root
    simpa only [moveWord,decode_mask] using congrArg (decode 28) root
  have fixed : (decode 28 EFLK8ThreeTable.root).image (edgeAt 15673952) = {3,10,16,21} := by decide +kernel
  refine ⟨A.edge.trans B.edge,A.vertex.trans B.vertex,?_,?_⟩
  · rw [← first] at fixed
    change M.image (fun i => edgeAt 15673952 (A.edge i)) = _
    simpa only [image_image,Function.comp_def] using fixed
  · intro i x
    exact (endpoints B _ _).trans (endpoints A i x)

end EFLK8FactorTransport
