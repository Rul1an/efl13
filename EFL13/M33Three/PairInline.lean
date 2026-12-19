module
public import EFL13.M33Three.PairSlotTable
public import EFL13.M33Three.WordTableTwoQuad99
@[expose] public section

namespace EFLPairDerivation.Inline
open EFLWordCover EFLPaintedLeaf EFLMaskTable

theorem leaf {ms : List Nat} {b : Nat} (ex : Excludes ms b) (gs : List (List Nat)) (p : Nat)
    (ok : bounded ms && fast ms gs p b allShortBits = true) : Done ms :=
  Done.leaf (Bool.and_eq_true_iff.mp ok).1
    (accepts_of_fast all_short ex (Bool.and_eq_true_iff.mp ok).2)

theorem stop {ms : List Nat} : ∀ a ∈ ([] : List Nat), Done (a :: ms) := by simp

theorem nextCase {ms : List Nat} {a : Nat} {ls : List Nat} (ok : Done (a :: ms))
    (rest : ∀ b ∈ ls, Done (b :: ms)) : ∀ b ∈ a :: ls, Done (b :: ms) := by
  intro b mem
  rcases List.mem_cons.mp mem with rfl|h
  · exact ok
  · exact rest b h

end EFLPairDerivation.Inline
