module
public import EFL13.Rank5Local.K8Orbit
@[expose] public section
namespace EFLK8Light
open Finset LL EFLMask EFLK8Rows EFLK8Rows.Encode EFLK8Transport
private theorem row_move (p : Nat) (len : ms.length = 4) (i : Fin 4) :
    (move p ms)[i.val]?.getD 0 = moveWord p (ms[i.val]?.getD 0) := by
  have bound : i.val < ms.length := by rw [len]; exact i.isLt
  simp [move,List.getElem?_eq_getElem bound]

theorem bits_move (p : Nat) (len : ms.length = 4) (i : Fin 4) :
    bits (move p ms) i = (bits ms i).image (edgeAt p) := by
  simp only [bits,row_move p len,moveWord,decode_mask]

theorem marks_move (p : Nat) (h : Function.Injective (vertexAt p)) (len : ms.length = 4) :
    ∀ (a : Fin 5) i, mark ms a i ↔ mark (move p ms) a (edgeAt p i) := by
  intro a i
  by_cases lt : a.val < 4
  · let b : Fin 4 := ⟨a.val,lt⟩
    suffices rel : i ∈ bits ms b ↔ edgeAt p i ∈ bits (move p ms) b by
      simpa only [mark,EFLK8Packing.owned,bits,decode,mem_filter,mem_univ,true_and,b] using rel
    rw [bits_move p len,mem_image]
    constructor
    · exact fun hi => ⟨i,hi,rfl⟩
    · rintro ⟨j,hj,e⟩
      have inj : Function.Injective (edgeAt p) := (packed p h).edge.injective
      exact inj e ▸ hj
  · have l : ms.length ≤ a.val := by rw [len]; omega
    have r : (move p ms).length ≤ a.val := by simpa [move] using l
    simp [mark,EFLK8Packing.owned,List.getElem?_eq_none l,List.getElem?_eq_none r]

theorem colour_of_move (p : Nat) (h : Function.Injective (vertexAt p)) (len : ms.length = 4) :
    EFL13Completion.Colorable (EFLK8Packing.family (move p ms)) → EFL13Completion.Colorable (EFLK8Packing.family ms) := by
  exact transferPacked p h _ _ (marks_move p h len)

end EFLK8Light
