module
public import EFL13.M33Three.ReciprocalPullSep
public import EFL13.M33Three.ReciprocalReserveBoth
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

/-- Restrict the first row to four pairs. Its two separating witnesses
    remain in the full row, and neither of the other rows changes. -/
theorem shortenSep19 (p433 : SepPanel lev7 4 3 3) (p443 : SepPanel lev7 4 4 3)
    (v443 : SepPanel lev6 4 4 3) (v444 : SepPanel lev6 4 4 4)
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (shape : (degree Q a,degree Q b,degree Q c,(Outside.away Q T).card) ∈ goodFour) : Colorable Q := by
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
  obtain ⟨ra,sa⟩ := rowLaw60 q h.mem ha
  obtain ⟨rb,sb⟩ := rowLaw60 q h.mem hb
  obtain ⟨rc,sc⟩ := rowLaw60 q h.mem hc
  have limits : ∀ u ∈ goodFour, 5 ≤ u.1 ∧ 4 ≤ u.2.2.1 := by decide +kernel
  obtain ⟨da,dc⟩ := limits _ shape
  change 5 ≤ degree Q a at da
  change 4 ≤ degree Q c at dc
  obtain ⟨A,subA,four⟩ := exists_subset_card_eq (show 4 ≤ (row60 Q T a).card by omega)
  have short : Row Tᶜ A :=
    ⟨fun _ m => ra.inside _ (subA m),fun _ m => ra.size _ (subA m),
      fun _ m _ n => ra.apart _ (subA m) _ (subA n)⟩
  have finish {source : Layer} {s j k : ℕ} (st : Stage s source) (p : SepPanel source 4 j k)
      (hs : (Outside.away Q T).card = s)
      (bj : (row60 Q T b).card = j) (ck : (row60 Q T c).card = k) : Colorable Q := by
    obtain ⟨g,w,r,s,L,l,M,m,ok⟩ := pullSep st p y lin out short rb rc
      (subA.trans (row a)) (row b) (row c)
      (Disjoint.mono_left subA (apart60 q h.mem ha hb h.ab))
      (Disjoint.mono_left subA (apart60 q h.mem ha hc h.ac))
      (apart60 q h.mem hb hc h.bc) hs four bj ck
    exact separateSolve q cap h da dc g w r s ⟨L,subA l,M,subA m,ok⟩
  simp only [goodFour,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shape
  rcases shape with d|d|d|d
  · obtain ⟨_,u,z,j⟩ := d
    exact finish stage7 p433 j (by omega) (by omega)
  · obtain ⟨_,u,z,j⟩ := d
    exact finish stage7 p443 j (by omega) (by omega)
  · obtain ⟨_,u,z,j⟩ := d
    exact finish stage6 v443 j (by omega) (by omega)
  obtain ⟨_,u,z,j⟩ := d
  exact finish stage6 v444 j (by omega) (by omega)

theorem fortySep (p433 : SepPanel lev7 4 3 3) (p443 : SepPanel lev7 4 4 3)
    (v443 : SepPanel lev6 4 4 3) (v444 : SepPanel lev6 4 4 4)
    (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 19) : Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := full19 lin sz cap t
  apply of_completion
  obtain ⟨T,a,b,c,h,m⟩ := windowFour li u
  exact shortenSep19 p433 p443 v443 v444 ⟨sm,li,covers_completion _⟩ top h m

end EFL13M33Three.QuadNine.Walk10
