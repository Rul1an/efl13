module
public import EFL13.Outer8.FirstSeen
public import Mathlib.GroupTheory.Perm.ViaEmbedding
@[expose] public section
namespace EFLOuter8
open Finset EFLMask
/-- Digit zero occupies the first exterior point, which every admissible permutation fixes. -/
def slotFn (c : Digit) : LL.P := ⟨if c=0 then 5 else c.val-1, by split <;> omega⟩
def slot : Digit ↪ LL.P := ⟨slotFn,by decide +kernel⟩
noncomputable def act (p : Equiv.Perm Digit) := p.viaEmbedding slot
theorem slot_zero : slot 0 = outPoint 0 := by decide +kernel
theorem slot_anchor : ∀ a : Fin 5, slot a.succ = anchor a := by decide +kernel
theorem ext_ne_slot : ∀ x : Pt, x ≠ 0 → ∀ c : Digit, slot c ≠ outPoint x := by decide +kernel
theorem act_out (p : Equiv.Perm Digit) (zero : p 0 = 0) (x : Pt) : act p (outPoint x) = outPoint x := by
  by_cases eq : x = 0
  · subst x;rw [← slot_zero,act,Equiv.Perm.viaEmbedding_apply,zero]
  · apply Equiv.Perm.viaEmbedding_apply_of_notMem
    rintro ⟨c,h⟩;exact ext_ne_slot x eq c h
theorem digit_cases (c : Digit) : c = 0 ∨ ∃ a : Fin 5, c = a.succ := by exact Fin.cases (.inl rfl) (fun a => .inr ⟨a,rfl⟩) c
theorem act_succ (p : Equiv.Perm Digit) (zero : p 0 = 0) (a : Fin 5) :
    ∃ b : Fin 5, p a.succ = b.succ ∧ act p (anchor a) = anchor b := by
  rcases digit_cases (p a.succ) with eq | ⟨b,h⟩
  · have := p.injective (eq.trans zero.symm);simp at this
  · exact ⟨b,h,by rw [← slot_anchor,← slot_anchor,act,Equiv.Perm.viaEmbedding_apply,h]⟩
theorem act_base (p : Equiv.Perm Digit) (zero : p 0 = 0) : base.map (act p).toEmbedding = base := by
  apply eq_of_subset_of_card_le _ (by rw [card_map])
  intro z hz
  obtain ⟨y,yb,rfl⟩ := mem_map.mp hz
  rw [anchors] at yb
  obtain ⟨a,_,rfl⟩ := mem_image.mp yb
  obtain ⟨b,_,h⟩ := act_succ p zero a
  exact h ▸ anchor_in b
theorem act_top (p : Equiv.Perm Digit) (zero : p 0 = 0) (m : Nat) :
    (top m).map (act p).toEmbedding = top m := by
  unfold top;rw [map_map];congr 1
  apply Function.Embedding.ext;intro x;exact act_out p zero x
theorem small_succ (a : Fin 5) : small a.succ = {anchor a} := finite_small a
theorem act_lift (p : Equiv.Perm Digit) (zero : p 0 = 0) (m : Nat) (c : Digit) :
    (lifted m c).map (act p).toEmbedding = lifted m (p c) := by
  rw [lifted,map_union,act_top p zero,lifted]
  rcases digit_cases c with rfl | ⟨a,rfl⟩
  · simp [zero,small_empty]
  · obtain ⟨b,h,atB⟩ := act_succ p zero a
    simp [h,small_succ,atB]
theorem available_relabel (s : List Nat) (k : Nat → Digit) (p : Equiv.Perm Digit) {a b : Fin 5}
    (h : p a.succ = b.succ) (x : Pt) : available s (p ∘ k) b x = available s k a x := by
  unfold available
  congr 1
  apply List.any_congr rfl
  intro m
  have eq : (p (k m)).val = b.val+1 ↔ (k m).val = a.val+1 := by
    change (p (k m)).val = b.succ.val ↔ (k m).val = a.succ.val
    rw [← h,Fin.val_inj,Fin.val_inj,Equiv.apply_eq_iff_eq]
  simp only [Function.comp_apply,beq_eq_decide,eq]
end EFLOuter8
