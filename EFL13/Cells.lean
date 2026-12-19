module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

namespace EFLThree
open Finset

abbrev Point := Fin 13
abbrev Line := Finset Point

/-- Membership mask of a point. Bits of weights 1, 2 and 4 indicate A, B and C respectively. -/
def kind (A B C : Line) (x : Point) : Fin 8 :=
  if x ∈ A then
    if x ∈ B then (if x ∈ C then 7 else 3) else (if x ∈ C then 5 else 1)
  else
    if x ∈ B then (if x ∈ C then 6 else 2) else (if x ∈ C then 4 else 0)

def signature (A B C : Line) (i : Fin 8) : ℕ :=
  (univ.filter fun x => kind A B C x = i).card

theorem perm_of_signature (A B C A' B' C' : Line)
    (h : ∀ i, signature A B C i = signature A' B' C' i) :
    ∃ e : Equiv.Perm Point, ∀ x, kind A' B' C' (e x) = kind A B C x := by
  let e (i : Fin 8) : {x // kind A B C x = i} ≃ {x // kind A' B' C' x = i} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype,signature] using h i)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem signature_of_perm (A B C A' B' C' : Line) (e : Equiv.Perm Point)
    (h : ∀ x, kind A' B' C' (e x) = kind A B C x) (i : Fin 8) :
    signature A B C i = signature A' B' C' i := by
  let fiber : {x // kind A B C x = i} ≃ {x // kind A' B' C' x = i} :=
    { toFun := fun x => ⟨e x.val,(h _).trans x.property⟩
      invFun := fun y => ⟨e.symm y.val, by
        rw [← h (e.symm y.val),e.apply_symm_apply]
        exact y.property⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  simpa only [Fintype.card_subtype,signature] using Fintype.card_congr fiber

private def bitA : Finset (Fin 8) := {1,3,5,7}
private def bitB : Finset (Fin 8) := {2,3,6,7}
private def bitC : Finset (Fin 8) := {4,5,6,7}

/-- Membership in the three anchors is exactly encoded by the mask. -/
private theorem decode (A B C : Line) (x : Point) :
    (kind A B C x ∈ bitA ↔ x ∈ A) ∧ (kind A B C x ∈ bitB ↔ x ∈ B) ∧
    (kind A B C x ∈ bitC ↔ x ∈ C) := by
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;>
    simp only [kind,a,b,c,ite_true,ite_false] <;> decide

theorem mem_of_kind_eq (A B C A' B' C' : Line) (x y : Point)
    (h : kind A B C x = kind A' B' C' y) :
    (x∈A ↔ y∈A') ∧ (x∈B ↔ y∈B') ∧ (x∈C ↔ y∈C') := by
  have H := decode A B C x
  rw [h] at H
  have K := decode A' B' C' y
  exact ⟨H.1.symm.trans K.1,H.2.1.symm.trans K.2.1,H.2.2.symm.trans K.2.2⟩

/-- Cardinalities represented by the eight cells. -/
structure Valid (s : Fin 8 → ℕ) (A B C : Line) : Prop where
  total : s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 = 13
  cardA : s 1 + s 3 + s 5 + s 7 = A.card
  cardB : s 2 + s 3 + s 6 + s 7 = B.card
  cardC : s 4 + s 5 + s 6 + s 7 = C.card
  cardAB : s 3 + s 7 = (A ∩ B).card
  cardAC : s 5 + s 7 = (A ∩ C).card
  cardBC : s 6 + s 7 = (B ∩ C).card
  cardABC : s 7 = (A ∩ B ∩ C).card

private theorem count_cells (A B C U : Line) (T : Finset (Fin 8))
    (ok : ∀ x, kind A B C x ∈ T ↔ x ∈ U) :
    ∑ i ∈ T, signature A B C i = U.card := by
  have eq : univ.filter (fun x => kind A B C x ∈ T) = U := by ext x; simpa using ok x
  exact (sum_card_fiberwise_eq_card_filter univ T (kind A B C)).trans (congrArg Finset.card eq)

theorem valid_signature (A B C : Line) : Valid (signature A B C) A B C := by
  let s := signature A B C
  have eq {U : Line} {T : Finset (Fin 8)} (ok : ∀ x, kind A B C x ∈ T ↔ x ∈ U) :
      ∑ i ∈ T, s i = U.card := count_cells A B C U T ok
  have allCells : ({0,1,2,3,4,5,6,7} : Finset (Fin 8)) = univ := by decide
  have tot := eq (U:=univ) (T:={0,1,2,3,4,5,6,7}) (fun x => by simp [allCells])
  have ha := eq (U:=A) (T:={1,3,5,7}) (fun x => (decode A B C x).1)
  have hb := eq (U:=B) (T:={2,3,6,7}) (fun x => (decode A B C x).2.1)
  have hc := eq (U:=C) (T:={4,5,6,7}) (fun x => (decode A B C x).2.2)
  have hab := eq (U:=A∩B) (T:={3,7}) (fun x => by
    have e : ({3,7} : Finset (Fin 8)) = bitA ∩ bitB := by decide
    simp only [e,mem_inter,(decode A B C x).1,(decode A B C x).2.1])
  have hac := eq (U:=A∩C) (T:={5,7}) (fun x => by
    have e : ({5,7} : Finset (Fin 8)) = bitA ∩ bitC := by decide
    simp only [e,mem_inter,(decode A B C x).1,(decode A B C x).2.2])
  have hbc := eq (U:=B∩C) (T:={6,7}) (fun x => by
    have e : ({6,7} : Finset (Fin 8)) = bitB ∩ bitC := by decide
    simp only [e,mem_inter,(decode A B C x).2.1,(decode A B C x).2.2])
  have habc := eq (U:=A∩B∩C) (T:={7}) (fun x => by
    have e : ({7} : Finset (Fin 8)) = bitA ∩ bitB ∩ bitC := by decide
    simp only [e,mem_inter,(decode A B C x).1,(decode A B C x).2.1,(decode A B C x).2.2])
  simp +decide [sum_insert] at tot ha hb hc hab hac hbc habc
  change Valid s A B C
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by simpa only [inter_assoc] using habc⟩

end EFLThree
