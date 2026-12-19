module
public import EFL13.M33Three.ReciprocalTwoBatchShortTwenty
public import EFL13.M33Three.ReciprocalTwoBatchLow17Completion
public import EFL13.M33Three.ReciprocalTwoBatchWide53
public import EFL13.M33Three.ReciprocalTwoBatchTwinSolve
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

variable {Q : Family} {T : Line} {a b c : Fin 13}

structure WideTables17 : Prop where
  x6433 : SepPanel lev6 4 3 3
  x5433 : SepPanel lev5 4 3 3
  x5443 : SepPanel lev5 4 4 3
  x4443 : SepPanel lev4 4 4 3
  x3053 : WidePanel53 lev3
  x4224 : twinPanel lev4
  x3224 : twinPanel lev3
  x2224 : twinPanel lev2

theorem solve664 (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (p : WidePanel53 lev3) (da : degree Q a = 6) (db : degree Q b = 6)
    (dc : degree Q c = 4) (hs : (Outside.away Q T).card = 3) : Colorable Q := by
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
  obtain ⟨g,w,e,i,v⟩ := pullWide53 stage3 p y lin out ra rb rc
    (row a) (row b) (row c) (apart60 q h.mem ha hb h.ab)
    (apart60 q h.mem ha hc h.ac) (apart60 q h.mem hb hc h.bc)
    hs (by omega) (by omega) (by omega)
  rcases v with v|v
  · exact oneSeven q cap h da dc.ge g w e i v
  exact separateSolve q cap h (by omega) dc.ge g w e i v

def rest17 : List Shape60 := [(5,5,3,6),(6,5,3,5),(6,6,3,4),(6,6,6,1)]

theorem wide17 (p : WideTables17) (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (h : Centre60 Q T a b c)
    (m : (degree Q a,degree Q b,degree Q c,(Outside.away Q T).card) ∈ large17)
    (bad : ¬ Colorable Q) :
    (degree Q a,degree Q b,degree Q c,(Outside.away Q T).card) ∈ rest17 := by
  have sa := (rowLaw60 q h.mem (show a ∈ T by simp [h.shape])).2
  have sb := (rowLaw60 q h.mem (show b ∈ T by simp [h.shape])).2
  have sc := (rowLaw60 q h.mem (show c ∈ T by simp [h.shape])).2
  simp only [large17,rest17,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m ⊢
  rcases m with i|i|i|d|d|d|d|d|d|d|d|i
  · exact .inl i
  · exact .inr (.inl i)
  · exact .inr (.inr (.inl i))
  · obtain ⟨i,j,k,r⟩ := d
    exact (bad (finishSep q cap h (by omega) (by omega) (by omega) stage6 p.x6433 r (by omega) (by omega))).elim
  · obtain ⟨i,j,k,r⟩ := d
    exact (bad (finishSep q cap h (by omega) (by omega) (by omega) stage5 p.x5433 r (by omega) (by omega))).elim
  · obtain ⟨i,j,k,r⟩ := d
    exact (bad (finishSep q cap h (by omega) (by omega) (by omega) stage5 p.x5443 r (by omega) (by omega))).elim
  · obtain ⟨i,j,k,r⟩ := d
    exact (bad (finishSep q cap h (by omega) (by omega) (by omega) stage4 p.x4443 r (by omega) (by omega))).elim
  · obtain ⟨i,j,k,r⟩ := d
    exact (bad (solve664 q cap h p.x3053 i j k r)).elim
  · obtain ⟨_,_,k,r⟩ := d
    exact (bad (solveTwin stage4 p.x4224 q cap h r k)).elim
  · obtain ⟨_,_,k,r⟩ := d
    exact (bad (solveTwin stage3 p.x3224 q cap h r k)).elim
  · obtain ⟨_,_,k,r⟩ := d
    exact (bad (solveTwin stage2 p.x2224 q cap h r k)).elim
  exact .inr (.inr (.inr i))

theorem afterWide17 (p : WideTables17) (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 17) (bad : ¬ Colorable Q) :
    ∃ T a b c, Centre60 (completion Q) T a b c ∧
      (degree (completion Q) a,degree (completion Q) b,degree (completion Q) c,
        (Outside.away (completion Q) T).card) ∈ rest17 := by
  obtain ⟨_,u,li,sm,top⟩ := fullLow17 lin sz cap t
  have no : ¬ Colorable (completion Q) := fun col => bad (of_completion col)
  obtain ⟨D,x,y,z,h,m⟩ := bad17Centre li sm top u no
  exact ⟨D,x,y,z,h,wide17 p ⟨sm,li,covers_completion _⟩ top h m no⟩
end EFL13M33Three.QuadNine.Walk10
