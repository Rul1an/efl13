module
public import Mathlib.Tactic.FinCases
public import EFL13.PaschDec10.Row0
public import EFL13.PaschDec10.Row1
public import EFL13.PaschDec10.Row2
public import EFL13.PaschDec10.Row3
public import EFL13.PaschDec10.Row4
public import EFL13.PairCompletion
public import EFL13.Decode
@[expose] public section

namespace EFLPasch
open EFL13Geometry EFL13Completion EFLMask Finset
def core : Fin 5 → List Nat
  | 0 => core0
  | 1 => core1
  | 2 => core2
  | 3 => core3
  | 4 => core4

theorem colour_fixed (k : Fin 5) (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core k, F a)
    (sz : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) : EFLTree.Colourable 13 13 F := by
  fin_cases k
  · exact colour0 F lin fixed sz
  · exact colour1 F lin fixed sz
  · exact colour2 F lin fixed sz
  · exact colour3 F lin fixed sz
  · exact colour4 F lin fixed sz

/-- A five through the common anchor of the three opposite Pasch pairs. Each
of the other four triples may carry its own anchor from the five. The embedding
sends the points of the displayed subconfiguration into the original family. -/
theorem of_embedded_pasch {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (k : Fin 5) (e : Fin 13 ≃ Fin 13)
    (placed : ∀ a ∈ core k, (decode 13 a).map e.toEmbedding ∈ Q) : Colorable Q := by
  let τ := e.symm.toEmbedding
  let F (a : Nat) := ∃ L ∈ Q, mask (L.map τ) = a
  have ov (A B : Line) : EFLTree.overlap 13 (mask (A.map τ)) (mask (B.map τ)) = (A ∩ B).card := by
    rw [overlap_mask, ← map_inter,card_map]
  have linear : EFLTree.Linear 13 F := by
    rintro a b ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ ne
    rw [ov]
    exact lin A hA B hB (fun e => ne (congrArg (fun L : Line => mask (L.map τ)) e))
  have small : ∀ i : Fin 5, (core i).all (· < 8192) = true := by decide +kernel
  have fixed (a) (ha : a ∈ core k) : F a := by
    refine ⟨_,placed a ha,?_⟩
    have eq : ((decode 13 a).map e.toEmbedding).map τ = decode 13 a := by
      ext x
      simp [τ]
    rw [eq,mask_decode (of_decide_eq_true (List.all_eq_true.mp (small k) a ha))]
  have sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a := by
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨mask_lt _,by simpa [ov] using size A hA⟩
  obtain ⟨f,h⟩ := colour_fixed k F linear fixed sizes
  refine ⟨fun L => f (mask (L.val.map τ)), ?_⟩
  rintro A B ne ⟨x,xa,xb⟩
  exact h _ _ ⟨A.val,A.property,rfl⟩ ⟨B.val,B.property,rfl⟩
    (fun eq => ne (Subtype.ext (map_injective τ (mask_injective eq))))
    (by rw [ov]; exact card_pos.mpr ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩)


/-- A labelled embedding is a witness one can transport through the main dispatcher. -/
def containsPasch (Q : Family) : Prop :=
  ∃ (k : Fin 5) (e : Equiv.Perm (Fin 13)), ∀ a ∈ core k, (decode 13 a).map e.toEmbedding ∈ Q

theorem containsPasch_colorable {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (h : containsPasch Q) : Colorable Q := by
  obtain ⟨k,e,placed⟩ := h
  exact of_embedded_pasch size lin k e placed

end EFLPasch
