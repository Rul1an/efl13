module
import all EFL13.M33Three.ReciprocalTwoBatchLink332
public import EFL13.M33Three.ReciprocalTwoBatchLink332
public import EFL13.M33Three.ReciprocalTwoBatchShift16
public import Batteries.Tactic.OpenPrivate
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

open private wholeRow332 closeLink332 avoid332 from EFL13.M33Three.ReciprocalTwoBatchLink332
theorem apply333 {source : Layer} {s : ℕ} (st : Stage s source) (p : Panel333 source)
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (hs : (Outside.away Q T).card = s) (dc : degree Q c = 4) : Colorable Q := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have sub (M) (m : M ∈ Outside.away Q T) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear (Outside.away Q T) := fun M m N n => q.linear M (sub M m) N (sub N n)
  have out (M) (m : M ∈ Outside.away Q T) : M ⊆ Tᶜ ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  have ha : a ∈ T := by simp [h.shape]
  have hb : b ∈ T := by simp [h.shape]
  have hc : c ∈ T := by simp [h.shape]
  obtain ⟨cb,ba⟩ := h.sorted
  obtain ⟨R,r,sr,ra,na,ca⟩ := chooseLong332 q cap h.mem ha (by omega)
  obtain ⟨S,u,ss,rb,nb,cb'⟩ := chooseLong332 q cap h.mem hb (by omega)
  obtain ⟨rc,nc,cc⟩ := wholeRow332 q cap h.mem hc
  obtain ⟨g,w,x,z,t,i,v1,v2⟩ := pull333 st p y lin out ra rb rc na nb nc hs ca cb' (by omega)
  let A := (R.image (fun L => L \ T)).image g
  let B := (S.image (fun L => L \ T)).image g
  let C := (row60 Q T c).image g
  have meet : 1 ≤ (B ∩ C).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨v1,v2⟩⟩
  have size : (A ∪ B ∪ C).card ≤ 8 := by
    rw [union_assoc]
    have b' : B.card ≤ 3 := card_image_le.trans cb'.le
    have c' : C.card ≤ 3 := card_image_le.trans (by omega)
    have a' : A.card ≤ 3 := card_image_le.trans ca.le
    have := card_union_add_card_inter B C
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨j,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∪ B ∪ C).card < (univ : Finset Shade).card by rw [card_univ,Fintype.card_fin]; omega)
  simp only [mem_union,not_or] at fresh
  have av : ∀ L ∈ R ∪ S ∪ fan60 Q T c, g (L \ T) ≠ j := avoid332 fresh.1.1 fresh.1.2 fresh.2
  obtain ⟨f,pf,lo⟩ := retainedTwoFree q h.mem h.shape cap r u g w
    ⟨⟨j.val,by have := j.isLt; omega⟩,j.isLt,fun _ l e => av _ l (Fin.ext e)⟩
    (projectedRain q h.mem ha r g x) (projectedRain q h.mem hb u g z) t
  have last : PureRow (freshRow Q T c (fan60 Q T c)) := by
    refine ⟨fun _ l => reservePair q cap l,?_⟩
    exact leftCount q h.mem cap hc (Subset.refl _) (k:=4) (by have := fanCount h.mem hc; omega)
  exact closeLink332 (V:=∅) (W:=∅) q h (longHigh332 q h.mem cap ha r sr.ge)
    (by simpa using longHigh332 q h.mem cap hb u ss.ge)
    (by simpa using last) (f:=f) (by simpa using pf) (by simpa using lo)
end EFL13M33Three.QuadNine.Walk10
