module
public import EFL13.M33Three.ReciprocalSepForty
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

/-- Restrict the first row to any size supported by a separating panel.
    A separating pair in the restricted row also belongs to the whole row. -/
theorem finishSep {source : Layer} {s i j k : ℕ}
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : 5 ≤ degree Q a) (dc : 4 ≤ degree Q c) (ai : i ≤ (row60 Q T a).card)
    (st : Stage s source) (p : SepPanel source i j k)
    (hs : (Outside.away Q T).card = s)
    (bj : (row60 Q T b).card = j) (ck : (row60 Q T c).card = k) : Colorable Q := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have sub (M) (m : M ∈ Outside.away Q T) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear (Outside.away Q T) := fun M m N n => q.linear M (sub M m) N (sub N n)
  have out (M) (m : M ∈ Outside.away Q T) : M ⊆ Tᶜ ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  have row (x) : row60 Q T x ⊆ net Tᶜ (Outside.away Q T) := by
    intro e he
    obtain ⟨M,m,rfl⟩ := mem_image.mp he
    obtain ⟨ne,hx⟩ := mem_erase.mp m
    obtain ⟨mq,d⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact (projected60 q cap h.mem (M := M)
      (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mq⟩,Or.inl d⟩)).1
  have ha : a ∈ T := by simp [h.shape]
  have hb : b ∈ T := by simp [h.shape]
  have hc : c ∈ T := by simp [h.shape]
  have ra := (rowLaw60 q h.mem ha).1
  have rb := (rowLaw60 q h.mem hb).1
  have rc := (rowLaw60 q h.mem hc).1
  obtain ⟨A,subA,len⟩ := exists_subset_card_eq ai
  have short : Row Tᶜ A :=
    ⟨fun _ m => ra.inside _ (subA m),fun _ m => ra.size _ (subA m),
      fun _ m _ n => ra.apart _ (subA m) _ (subA n)⟩
  obtain ⟨g,w,r,t,L,l,M,m,ok⟩ := pullSep st p y lin out short rb rc
    (subA.trans (row a)) (row b) (row c)
    (Disjoint.mono_left subA (apart60 q h.mem ha hb h.ab))
    (Disjoint.mono_left subA (apart60 q h.mem ha hc h.ac))
    (apart60 q h.mem hb hc h.bc) hs len bj ck
  exact separateSolve q cap h da dc g w r t ⟨L,subA l,M,subA m,ok⟩

theorem shortenSep20 (p443 : SepPanel lev7 4 4 3) (v444 : SepPanel lev6 4 4 4)
    (p444 : SepPanel lev7 4 4 4)
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (shape : (degree Q a,degree Q b,degree Q c,(Outside.away Q T).card) ∈
      [(6,5,4,7),(6,5,5,6),(5,5,5,7)]) : Colorable Q := by
  have sa := (rowLaw60 q h.mem (show a ∈ T by simp [h.shape])).2
  have sb := (rowLaw60 q h.mem (show b ∈ T by simp [h.shape])).2
  have sc := (rowLaw60 q h.mem (show c ∈ T by simp [h.shape])).2
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shape
  rcases shape with ⟨da,db,dc,hs⟩|⟨da,db,dc,hs⟩|⟨da,db,dc,hs⟩
  · exact finishSep q cap h (by omega) (by omega) (by omega) stage7 p443 hs (by omega) (by omega)
  · exact finishSep q cap h (by omega) (by omega) (by omega) stage6 v444 hs (by omega) (by omega)
  exact finishSep q cap h (by omega) (by omega) (by omega) stage7 p444 hs (by omega) (by omega)

end EFL13M33Three.QuadNine.Walk10
