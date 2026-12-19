module
public import EFL13.M33Three.ReciprocalPullSep
public import EFL13.M33Three.ReciprocalTwoBatchReduction6
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

structure SepFour : Prop where
  p433 : SepPanel lev7 4 3 3
  p443 : SepPanel lev6 4 4 3
  p444 : Panel lev5 4 4 4
  p544 : Panel lev4 5 4 4

theorem shortenSep18 (p : SepFour)
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (shape : (degree Q a,degree Q b,degree Q c,(Outside.away Q T).card) ∈ goodSeven) :
    Colorable Q := by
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
  have ab := apart60 q h.mem ha hb h.ab
  have ac := apart60 q h.mem ha hc h.ac
  have bc := apart60 q h.mem hb hc h.bc
  have full (u : ∃ g, Works Tᶜ (Outside.away Q T) g ∧ Rain60 g (row60 Q T a) ∧
      Rain60 g (row60 Q T b) ∧ Rain60 g (row60 Q T c)) : Colorable Q := by
    have limits : ∀ v ∈ goodSeven, 5 ≤ v.1 ∧ 4 ≤ v.2.2.1 := by decide +kernel
    obtain ⟨da,dc⟩ := limits _ shape
    obtain ⟨g,w,f,e,i⟩ := u
    apply wide_finish q.linear q.size cap h da dc
    apply physical60 q h.mem cap g w
    intro x hx
    simp only [h.shape,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact f
    · exact e
    exact i
  simp only [goodSeven,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shape
  rcases shape with d|d|d|d|d|d|d
  · obtain ⟨x,u,z,j⟩ := d
    obtain ⟨g,w,e,i,sep⟩ := pullSep stage7 p.p433 y lin out ra rb rc
      (row a) (row b) (row c) ab ac bc j (by omega) (by omega) (by omega)
    exact separateSolve q cap h (by omega) (by omega) g w e i sep
  · obtain ⟨x,u,z,j⟩ := d
    obtain ⟨g,w,_,e,i⟩ := pullPanel stage6 panelTwo6 y lin out (emptyRow _) rb rc
      (empty_subset _) (row b) (row c) (by simp) (by simp) bc j rfl (by omega) (by omega)
    exact twoRows q cap h x (by omega) (by omega) g w e i
  · obtain ⟨x,u,z,j⟩ := d
    obtain ⟨g,w,e,i,sep⟩ := pullSep stage6 p.p443 y lin out ra rb rc
      (row a) (row b) (row c) ab ac bc j (by omega) (by omega) (by omega)
    exact separateSolve q cap h (by omega) (by omega) g w e i sep
  · obtain ⟨x,u,z,j⟩ := d
    obtain ⟨g,w,_,e,i⟩ := pullPanel stage5 panelTwo5 y lin out (emptyRow _) rb rc
      (empty_subset _) (row b) (row c) (by simp) (by simp) bc j rfl (by omega) (by omega)
    exact twoRows q cap h x (by omega) (by omega) g w e i
  · obtain ⟨x,u,z,j⟩ := d
    exact full (pullPanel stage4 panel54x553 y lin out ra rb rc
      (row a) (row b) (row c) ab ac bc j (by omega) (by omega) (by omega))
  · obtain ⟨x,u,z,j⟩ := d
    exact full (pullPanel stage5 p.p444 y lin out ra rb rc
      (row a) (row b) (row c) ab ac bc j (by omega) (by omega) (by omega))
  · obtain ⟨x,u,z,j⟩ := d
    exact full (pullPanel stage4 p.p544 y lin out ra rb rc
      (row a) (row b) (row c) ab ac bc j (by omega) (by omega) (by omega))

theorem fortyTwoSep (p : SepFour) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18) :
    Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := full18 lin sz cap t
  apply of_completion
  have space : LL.Space (completion Q) := ⟨sm,li,covers_completion _⟩
  by_cases n : narrow18 (completion Q)
  · exact Outside.SmallBook.narrowClosed _ space top u (pivot18 li u n) (lower18_all li u n) (pattern18 li u n)
  obtain ⟨T,a,b,c,h,m⟩ := windowReduced18 li u n
  exact shortenSep18 p space top h m

end EFL13M33Three.QuadNine.Walk10
