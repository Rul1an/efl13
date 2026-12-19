module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFLPasch
open Finset
abbrev Tri := Finset (Fin 6)
def stdTriple : Fin 4 → Tri
  | 0 => {0,1,2}
  | 1 => {0,3,4}
  | 2 => {1,3,5}
  | 3 => {2,4,5}

private def choosePoint (a b : Tri) : Fin 6 :=
  ((List.finRange 6).find? fun x => x ∈ a ∧ x ∈ b).getD 0

private def pointMap (a b c d : Tri) : Fin 6 → Fin 6
  | 0 => choosePoint a b
  | 1 => choosePoint a c
  | 2 => choosePoint a d
  | 3 => choosePoint b c
  | 4 => choosePoint b d
  | 5 => choosePoint c d

private def test (a b c d : Tri) : Bool :=
  let f := pointMap a b c d
  decide (Function.Injective f ∧ (stdTriple 0).image f = a ∧ (stdTriple 1).image f = b ∧
    (stdTriple 2).image f = c ∧ (stdTriple 3).image f = d)

private def triangles : List Tri :=
  [{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5},
   {1,2,3},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5},{2,4,5},{3,4,5}]

private theorem complete : ∀ a : Tri, a.card = 3 → a ∈ triangles := by decide +kernel
private def ok (a b : Tri) := decide ((a ∩ b).card ≤ 1)
private def fromFirst (a : Tri) : Bool :=
  triangles.all fun b => !ok a b || triangles.all fun c => !(ok a c && ok b c) ||
    triangles.all fun d => !(ok a d && ok b d && ok c d) || test a b c d

private theorem fixedFirst : fromFirst {0,1,2} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first1 : fromFirst {0,1,3} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first2 : fromFirst {0,1,4} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first3 : fromFirst {0,1,5} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first4 : fromFirst {0,2,3} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first5 : fromFirst {0,2,4} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first6 : fromFirst {0,2,5} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first7 : fromFirst {0,3,4} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first8 : fromFirst {0,3,5} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first9 : fromFirst {0,4,5} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first10 : fromFirst {1,2,3} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first11 : fromFirst {1,2,4} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first12 : fromFirst {1,2,5} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first13 : fromFirst {1,3,4} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first14 : fromFirst {1,3,5} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first15 : fromFirst {1,4,5} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first16 : fromFirst {2,3,4} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first17 : fromFirst {2,3,5} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first18 : fromFirst {2,4,5} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel
private theorem first19 : fromFirst {3,4,5} = true := by
  set_option maxRecDepth 8192 in
  decide +kernel

private theorem allFirst : triangles.all fromFirst = true := by
  simp only [triangles,List.all_cons,List.all_nil,fixedFirst,first1,first2,first3,first4,first5,first6,first7,first8,first9,first10,first11,first12,first13,first14,first15,first16,first17,first18,first19,Bool.and_self]

theorem ordered_tetrahedron (V : Fin 4 → Finset (Fin 6)) (size : ∀ i, (V i).card = 3)
    (linear : ∀ i j, i ≠ j → (V i ∩ V j).card ≤ 1) :
    ∃ e : Equiv.Perm (Fin 6), ∀ i, (stdTriple i).map e.toEmbedding = V i := by
  have v (i : Fin 4) := complete (V i) (size i)
  have o (i j : Fin 4) (ne : i ≠ j) : ok (V i) (V j) = true := decide_eq_true (linear i j ne)
  have h := List.all_eq_true.mp allFirst _ (v 0)
  have hb := List.all_eq_true.mp h _ (v 1)
  simp only [o 0 1 (by decide), Bool.not_true, Bool.false_or] at hb
  have hc := List.all_eq_true.mp hb _ (v 2)
  simp only [o 0 2 (by decide),o 1 2 (by decide),Bool.and_self,Bool.not_true,Bool.false_or] at hc
  have hd := List.all_eq_true.mp hc _ (v 3)
  simp only [o 0 3 (by decide),o 1 3 (by decide),o 2 3 (by decide),Bool.and_self,Bool.not_true,Bool.false_or] at hd
  obtain ⟨inj,a,b,c,d⟩ := of_decide_eq_true hd
  let f := pointMap (V 0) (V 1) (V 2) (V 3)
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨e,?_⟩
  intro i
  rw [Finset.map_eq_image,show (⇑e.toEmbedding : Fin 6 → Fin 6) = f by rfl]
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

end EFLPasch
