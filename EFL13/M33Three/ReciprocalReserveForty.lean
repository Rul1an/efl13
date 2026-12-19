module
public import EFL13.M33Three.ReciprocalReserveShort
public import EFL13.M33Three.ReciprocalPullPanel
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

theorem shorten19 (p : Panel lev7 4 3 3) (v : Panel lev6 4 4 3)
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
  obtain ⟨rb,sb⟩ := rowLaw60 q h.mem hb
  obtain ⟨rc,sc⟩ := rowLaw60 q h.mem hc
  have limits : ∀ u ∈ goodFour, 5 ≤ u.1 ∧ 4 ≤ u.2.2.1 ∧ u.2.1 + u.2.2.1 ≤ 10 := by decide +kernel
  obtain ⟨da,dc,bd⟩ := limits _ shape
  change 5 ≤ degree Q a at da
  change 4 ≤ degree Q c at dc
  change degree Q b + degree Q c ≤ 10 at bd
  obtain ⟨S,ss,sz,ra,sa⟩ := fanShort q h.mem ha da
  have asub : S.image (fun L => L \ T) ⊆ row60 Q T a := image_mono _ ss
  have ia := asub.trans (row a)
  have ib := row b
  have ic := row c
  have ab := Disjoint.mono_left asub (apart60 q h.mem ha hb h.ab)
  have ac := Disjoint.mono_left asub (apart60 q h.mem ha hc h.ac)
  have bc := apart60 q h.mem hb hc h.bc
  have pick : ∃ g, Works Tᶜ (Outside.away Q T) g ∧ Rain60 g (S.image (fun L => L \ T)) ∧
      Rain60 g (row60 Q T b) ∧ Rain60 g (row60 Q T c) := by
    simp only [goodFour,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shape
    rcases shape with d|d|d|d
    · obtain ⟨x,u,z,j⟩ := d
      exact pullPanel stage7 p y lin out ra rb rc ia ib ic ab ac bc j
        (by omega) (by omega) (by omega)
    · obtain ⟨x,u,z,j⟩ := d
      obtain ⟨g,w,f,e,i⟩ := pullPanel stage7 p y lin out rb ra rc ib ia ic ab.symm bc ac j
        (by omega) (by omega) (by omega)
      exact ⟨g,w,e,f,i⟩
    · obtain ⟨x,u,z,j⟩ := d
      exact pullPanel stage6 v y lin out ra rb rc ia ib ic ab ac bc j
        (by omega) (by omega) (by omega)
    obtain ⟨x,u,z,j⟩ := d
    obtain ⟨g,w,f,e,i⟩ := pullPanel stage6 v y lin out rb rc ra ib ic ia bc ab.symm ac.symm j
      (by omega) (by omega) (by omega)
    exact ⟨g,w,i,f,e⟩
  obtain ⟨g,w,f,e,i⟩ := pick
  exact shorten q cap h da dc bd S ss (by omega) g w f e i

theorem fortyFromTwo (p : Panel lev7 4 3 3) (v : Panel lev6 4 4 3)
    (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 19) : Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := full19 lin sz cap t
  apply of_completion
  obtain ⟨T,a,b,c,h,m⟩ := windowFour li u
  exact shorten19 p v ⟨sm,li,covers_completion _⟩ top h m

end EFL13M33Three.QuadNine.Walk10
