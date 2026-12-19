module
public import EFL13.Rank5Local.K8PackedAction
@[expose] public section

namespace EFLK8Transport
open Finset LL EFLMask EFLK8Rows EFLK8Rows.Encode

def moveWord (p w : Nat) := mask ((decode 28 w).image (edgeAt p))

def move (p : Nat) (ms : List Nat) := ms.map (moveWord p)

private theorem row_move (p : Nat) (ok : Admissible ms) (i : Fin 4) :
    (move p ms)[i.val]?.getD 0 = moveWord p (ms[i.val]?.getD 0) := by
  have bound : i.val < ms.length := by rw [ok.length]; exact i.isLt
  simp [move,List.getElem?_eq_getElem bound]

theorem bits_move (p : Nat) (ok : Admissible ms) (i : Fin 4) :
    bits (move p ms) i = (bits ms i).image (edgeAt p) := by
  simp only [bits,row_move p ok,moveWord,decode_mask]

theorem admissible_move (p : Nat) (h : Function.Injective (vertexAt p)) (ok : Admissible ms) :
    Admissible (move p ms) := by
  let A := packed p h
  have inj : Function.Injective (edgeAt p) := A.edge.injective
  refine ⟨by simpa [move] using ok.length,fun i => row_move p ok i ▸ mask_lt _,?_,?_,?_,?_⟩
  · intro i
    exact bits_move p ok i ▸ (ok.positive i).image _
  · intro i j ij
    simp only [bits_move p ok,card_image_of_injective _ inj]
    exact ok.sorted ij
  · intro a i hi j hj ne
    rw [bits_move p ok] at hi hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    change Disjoint (block (A.edge u)) (block (A.edge v))
    rw [← A.exteriorEdge,← A.exteriorEdge]
    exact (Finset.disjoint_map _).mpr (ok.matching a u hu v hv (fun eq => ne (congrArg _ eq)))
  · intro a b ne
    rw [bits_move p ok,bits_move p ok]
    apply disjoint_left.mpr
    intro j ha hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,e⟩ := mem_image.mp hb
    exact disjoint_left.mp (ok.separate a b ne) hu (inj e ▸ hv)

theorem marks_move (p : Nat) (h : Function.Injective (vertexAt p)) (ok : Admissible ms) :
    ∀ (a : Fin 5) i, mark ms a i ↔ mark (move p ms) a (edgeAt p i) := by
  intro a i
  by_cases lt : a.val < 4
  · let b : Fin 4 := ⟨a.val,lt⟩
    suffices rel : i ∈ bits ms b ↔ edgeAt p i ∈ bits (move p ms) b by
      simpa only [mark,EFLK8Packing.owned,bits,decode,mem_filter,mem_univ,true_and,b] using rel
    rw [bits_move p ok,mem_image]
    constructor
    · exact fun hi => ⟨i,hi,rfl⟩
    · rintro ⟨j,hj,e⟩
      have inj : Function.Injective (edgeAt p) := (packed p h).edge.injective
      exact inj e ▸ hj
  · have l : ms.length ≤ a.val := by rw [ok.length]; omega
    have r : (move p ms).length ≤ a.val := by simpa [move] using l
    simp [mark,EFLK8Packing.owned,List.getElem?_eq_none l,List.getElem?_eq_none r]

theorem colour_of_move (p : Nat) (h : Function.Injective (vertexAt p)) (ok : Admissible ms) :
    EFL13Completion.Colorable (EFLK8Packing.family (move p ms)) → EFL13Completion.Colorable (EFLK8Packing.family ms) := by
  exact transferPacked p h _ _ (marks_move p h ok)

theorem size_move (p : Nat) (h : Function.Injective (vertexAt p)) (ok : Admissible ms) :
    (EFLK8Packing.family ms).card = (EFLK8Packing.family (move p ms)).card :=
  family_size (packed p h) _ _ (marks_move p h ok)

end EFLK8Transport
