module
public import EFL13.ShortEightCases.CoverSearchEight
@[expose] public section

namespace EFLShortEight
open Finset

def edgeList : List Block :=
  (List.finRange 8).flatMap (fun x => (List.finRange 8).filterMap
    (fun y => if x < y then some {x,y} else none))

theorem edgeList_complete {e : Block} (h : e.card = 2) : e ∈ edgeList := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp h
  rcases ne.lt_or_gt with lt | gt
  · simp only [edgeList,List.mem_flatMap,List.mem_finRange,true_and]
    exact ⟨x,List.mem_filterMap.mpr ⟨y,List.mem_finRange y,by simp [lt]⟩⟩
  · simp only [edgeList,List.mem_flatMap,List.mem_finRange,true_and]
    exact ⟨y,List.mem_filterMap.mpr ⟨x,List.mem_finRange x,by simp [gt,pair_comm]⟩⟩

def firstEdge (E : Edges) : Option Block := edgeList.find? (fun p => decide (p ∈ E))

theorem firstEdge_some {E : Edges} {e : Block} (h : firstEdge E = some e) : e ∈ E :=
  of_decide_eq_true (List.find?_some (p := fun b : Block => decide (b ∈ E)) h)

theorem firstEdge_none {E : Edges} (sz : ∀ e ∈ E, e.card = 2)
    (h : firstEdge E = none) : E = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have nh := List.find?_eq_none.mp h e (edgeList_complete (sz e he))
  simp [he] at nh

end EFLShortEight

namespace EFLShortEight
open Finset

def indexedBlocks (e : Block) : List Block :=
  e :: (List.finRange 8).flatMap (fun x =>
    if x ∈ e then [] else insert x e :: (List.finRange 8).filterMap
      (fun y => if y ∉ e ∧ x < y then some (insert x (insert y e)) else none))

theorem indexedBlocks_complete {e B : Block} (h : e ∈ blockEdges B)
    (_ : 2 ≤ B.card) (hi : B.card ≤ 4) : B ∈ indexedBlocks e := by
  obtain ⟨sub,cp⟩ := mem_powersetCard.mp h
  have b2 : (B \ e).card ≤ 2 := by rw [card_sdiff_of_subset sub,cp]; omega
  have eq := union_sdiff_of_subset sub
  by_cases z : (B \ e).card = 0
  · have ez := card_eq_zero.mp z
    rw [ez,union_empty] at eq
    simp [indexedBlocks,eq]
  by_cases o : (B \ e).card = 1
  · obtain ⟨x,hx⟩ := card_eq_one.mp o
    have old : x ∉ e := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2
    have r : B = insert x e := by
      rw [hx,union_comm,singleton_union] at eq
      exact eq.symm
    refine List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨x,List.mem_finRange x,?_⟩))
    simp [old,r]
  · have two : (B \ e).card = 2 := by omega
    obtain ⟨x,y,n,hxy⟩ := card_eq_two.mp two
    have helper (x y : Label) (lt : x < y) (hx : B \ e = {x,y}) :
        B ∈ indexedBlocks e := by
      have nx : x ∉ e := (mem_sdiff.mp (hx.symm ▸ mem_insert_self x {y})).2
      have ny : y ∉ e := (mem_sdiff.mp (hx.symm ▸ mem_insert_of_mem (mem_singleton_self y))).2
      have rwB : B = insert x (insert y e) := by
        rw [hx,union_comm,insert_union,singleton_union] at eq
        exact eq.symm
      refine List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨x,List.mem_finRange x,?_⟩))
      simp only [nx,ite_false,List.mem_cons]
      exact Or.inr (List.mem_filterMap.mpr ⟨y,List.mem_finRange y,by simp [lt,ny,rwB]⟩)
    rcases n.lt_or_gt with lt | gt
    · exact helper x y lt hxy
    · exact helper y x gt (hxy.trans (pair_comm _ _))

theorem concreteSearch_complete (E : Edges) (C : Blocks) (leaf : Blocks → Bool)
    (ex : ExactCover E C) (slots_ok : ∀ i, slots C i ≤ 4)
    (room_ok : (∑ B ∈ C, excess B) ≤ E.card - 19)
    (fuel_ok : E.card ≤ 28)
    (checked : checkCovers firstEdge indexedBlocks leaf 28 E (fun _ => 4) (E.card-19) ∅ = true) :
    leaf C = true := by
  have ne (E : Edges) (C : Blocks) (ex : ExactCover E C) (h : firstEdge E = none) : E = ∅ := by
    refine firstEdge_none (fun e he => ?_) h
    obtain ⟨B,_,hb⟩ := mem_biUnion.mp (ex.spanning.symm ▸ he)
    exact (mem_powersetCard.mp hb).2
  have e := checkCovers_complete firstEdge indexedBlocks leaf ne
    (fun _ _ h => firstEdge_some h) (fun _ _ => indexedBlocks_complete) 28
    E C (fun _ => 4) (E.card-19) ∅ fuel_ok ex slots_ok room_ok checked
  simpa using e

end EFLShortEight
