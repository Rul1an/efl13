module
public import EFL13.F2Q0.CoverDomain
@[expose] public section

namespace EFLF2Q0
open Finset EFL13Geometry

def moveTicket (r c s : Equiv.Perm Coord) (p : Ticket) : Ticket :=
  (r p.1,c p.2.1,s p.2.2)

private theorem row_value (i : Coord) : (rowPt i).val = 1+i.val := rfl
private theorem col_value (i : Coord) : (colPt i).val = 5+i.val := rfl
private theorem sym_value (i : Coord) : (symPt i).val = 9+i.val := rfl

namespace EflAux0002
def coordForward (r c s : Equiv.Perm Coord) (x : Fin 13) : Fin 13 :=
  if h0 : x.val = 0 then 0
  else if h1 : x.val < 5 then rowPt (r ⟨x.val-1,by omega⟩)
  else if h2 : x.val < 9 then colPt (c ⟨x.val-5,by omega⟩)
  else symPt (s ⟨x.val-9,by have := x.isLt; omega⟩)

end EflAux0002
open EflAux0002 (coordForward)
private theorem coord_zero (r c s : Equiv.Perm Coord) : coordForward r c s 0 = 0 := rfl

private theorem coord_row (r c s : Equiv.Perm Coord) (i : Coord) :
    coordForward r c s (rowPt i) = rowPt (r i) := by
  have hn : (rowPt i).val ≠ 0 := by rw [row_value]; omega
  have h : (rowPt i).val < 5 := by rw [row_value]; omega
  simp only [coordForward,dite_eq_right hn,dite_eq_left h]
  congr 2
  exact Fin.ext (by change 1 + i.val - 1 = i.val; omega)

private theorem coord_col (r c s : Equiv.Perm Coord) (i : Coord) :
    coordForward r c s (colPt i) = colPt (c i) := by
  have hn : (colPt i).val ≠ 0 := by rw [col_value]; omega
  have h : ¬ (colPt i).val < 5 := by rw [col_value]; omega
  have hi : (colPt i).val < 9 := by rw [col_value]; omega
  simp only [coordForward,dite_eq_right hn,dite_eq_right h,dite_eq_left hi]
  congr 2
  exact Fin.ext (by change 5 + i.val - 5 = i.val; omega)

private theorem coord_sym (r c s : Equiv.Perm Coord) (i : Coord) :
    coordForward r c s (symPt i) = symPt (s i) := by
  have hn : (symPt i).val ≠ 0 := by rw [sym_value]; omega
  have h : ¬ (symPt i).val < 5 := by rw [sym_value]; omega
  have hi : ¬ (symPt i).val < 9 := by rw [sym_value]; omega
  simp only [coordForward,dite_eq_right hn,dite_eq_right h,dite_eq_right hi]
  congr 2
  exact Fin.ext (by change 9 + i.val - 9 = i.val; omega)

private theorem point_split : ∀ x : Fin 13,
    x = 0 ∨ (∃ i, x = rowPt i) ∨ (∃ i, x = colPt i) ∨ ∃ i, x = symPt i := by
  decide +kernel

namespace EflAux0002
theorem coord_left (r c s : Equiv.Perm Coord) (x : Fin 13) :
    coordForward r.symm c.symm s.symm (coordForward r c s x) = x := by
  rcases point_split x with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [coord_zero,coord_zero]
  · rw [coord_row,coord_row,Equiv.symm_apply_apply]
  · rw [coord_col,coord_col,Equiv.symm_apply_apply]
  · rw [coord_sym,coord_sym,Equiv.symm_apply_apply]

end EflAux0002
open EflAux0002 (coord_left)
def coordPerm (r c s : Equiv.Perm Coord) : Equiv.Perm (Fin 13) where
  toFun := coordForward r c s
  invFun := coordForward r.symm c.symm s.symm
  left_inv := coord_left r c s
  right_inv := by
    intro x
    exact coord_left r.symm c.symm s.symm x

theorem map_ticket (r c s : Equiv.Perm Coord) (p : Ticket) :
    (ticketLine p).map (coordPerm r c s).toEmbedding = ticketLine (moveTicket r c s p) := by
  simp only [ticketLine,moveTicket,map_insert,map_singleton]
  change {coordForward r c s (rowPt p.1),coordForward r c s (colPt p.2.1),
    coordForward r c s (symPt p.2.2)} = _
  rw [coord_row,coord_col,coord_sym]

private theorem first_row : ∀ i : Coord, rowPt i ∈ firstFive := by decide +kernel
private theorem second_col : ∀ i : Coord, colPt i ∈ secondFive false := by decide +kernel
private theorem first_part : ∀ x ∈ firstFive, x = 0 ∨ ∃ i, x = rowPt i := by decide +kernel
private theorem second_part : ∀ x ∈ secondFive false, x = 0 ∨ ∃ i, x = colPt i := by decide +kernel

private theorem fixes_first (r c s : Equiv.Perm Coord) :
    firstFive.image (coordPerm r c s) = firstFive := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rcases first_part y hy with rfl | ⟨i,rfl⟩
    · exact (by decide : (0 : Fin 13) ∈ firstFive)
    · change coordForward r c s (rowPt i) ∈ firstFive
      rw [coord_row]
      exact first_row _
  · rw [card_image_of_injective _ (coordPerm r c s).injective]

private theorem fixes_second (r c s : Equiv.Perm Coord) :
    (secondFive false).image (coordPerm r c s) = secondFive false := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rcases second_part y hy with rfl | ⟨i,rfl⟩
    · exact (by decide : (0 : Fin 13) ∈ secondFive false)
    · change coordForward r c s (colPt i) ∈ secondFive false
      rw [coord_col]
      exact second_col _
  · rw [card_image_of_injective _ (coordPerm r c s).injective]

theorem normalized_perm {Q : Family} {e : Equiv.Perm (Fin 13)}
    (h : normalized Q false e) (r c s : Equiv.Perm Coord) :
    normalized Q false (e.trans (coordPerm r c s)) := by
  unfold normalized at h ⊢
  have eq (L : EFL13Geometry.Line) :
      L.image (e.trans (coordPerm r c s)) = (L.image e).image (coordPerm r c s) := by
    rw [image_image]
    rfl
  simp only [eq]
  change (Q.filter _).image ((fun L : EFL13Geometry.Line => L.image (coordPerm r c s)) ∘
    (fun L : EFL13Geometry.Line => L.image e)) = _
  rw [← image_image,h,image_insert,image_singleton,fixes_first,fixes_second]

theorem masked_move_ticket {Q : Family} (e : Equiv.Perm (Fin 13))
    (r c s : Equiv.Perm Coord) (p : Ticket)
    (h : masked Q (e.trans (coordPerm r c s)) (ticketMask p)) :
    masked Q e (ticketMask (moveTicket r.symm c.symm s.symm p)) := by
  obtain ⟨L,hL,eq⟩ := h
  refine ⟨L,hL,?_⟩
  change EFLMask.mask (L.map e.toEmbedding) = EFLMask.mask (ticketLine _)
  apply congrArg EFLMask.mask
  apply map_injective (coordPerm r c s).toEmbedding
  rw [map_ticket,map_map]
  have back : moveTicket r c s (moveTicket r.symm c.symm s.symm p) = p := by
    rcases p with ⟨a,b,c⟩
    simp [moveTicket]
  rw [back]
  exact EFLMask.mask_injective eq

end EFLF2Q0
