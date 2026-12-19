module
public import EFL13.M33Three.QuadNineTrade
public import EFL13.M33Three.QuadNineSpare
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3200000
variable {F : Finset Line} {L : Line} {R : Point → Board} {c : Line → Fin 13}
theorem PartialRows.left3 (patch : PartialRows F L c R) (g : Space F) (four : L.card=4)
    (a) (ha : a ∈ L) (enough : 6 ≤ 2*r F L a + (R a).card) : BKW.degL (rest F L R) a ≤ 3 := by
  let A := (rest F L R).filter (fun e => e.1=a)
  let f (z : Cell) := (a,z.1)
  have inj : Set.InjOn f (R a) := fun _ h _ k e => patch.points a ha h k (Prod.mk.inj e).2
  have dis : Disjoint A ((R a).image f) := by
    apply disjoint_left.mpr
    intro e h k
    obtain ⟨z,hz,rfl⟩ := mem_image.mp k
    exact (mem_filter.mp (mem_filter.mp h).1).2 ⟨z.2,hz⟩
  have sub : A ∪ (R a).image f ⊆ (E F L).filter (fun e => e.1=a) := by
    intro e h
    rcases mem_union.mp h with left|right
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp left).1).1,(mem_filter.mp left).2⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp right
    exact mem_filter.mpr ⟨(patch.valid a ha z hz).1,rfl⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at le
  change A.card + (R a).card ≤ BKW.degL (E F L) a at le
  have lim := left_budget g ha
  rw [card_sdiff_of_subset (subset_univ L),card_univ,Fintype.card_fin,four] at lim
  change A.card ≤ 3
  omega

theorem Quad.tight (S : Quad F L) (q : PartialRows F L c R)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (enough : ∀ a ∈ L, 6 ≤ 2*r F L a + (R a).card)
    (cut : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked R (a,x)) :
    Room F L (outer F L) R := by
  intro e he
  have m : (e.1,e.2) ∈ E F L := (mem_filter.mp he).1
  obtain ⟨hl,hx,_⟩ := mem_E.mp m
  have left := q.left3 S.g S.four e.1 hl (enough _ hl)
  have one : deg (outer F L) e.2 ≤ 1 := by
    apply card_le_one.mpr
    intro M h N k
    by_contra ne
    obtain ⟨i,x⟩ := mem_thru.mp h
    obtain ⟨j,y⟩ := mem_thru.mp k
    exact disjoint_left.mp (dis M i N j ne) x y
  have sub : (rest F L R).filter (fun d => d.2 = e.2) ⊆
      (E F L).filter (fun d => d.2 = e.2) := filter_subset_filter _ (filter_subset _ _)
  have right : BKW.degR (rest F L R) e.2 ≤ BKW.degR (E F L) e.2 := card_le_card sub
  have bd := right_budget S.g hx
  rw [S.four] at bd
  change BKW.degR (E F L) e.2 + deg (Anc F L) e.2 ≤ 4 at bd
  change max _ _ + deg (outer F L) e.2 ≤ 4
  by_cases h : deg (outer F L) e.2 ≤ deg (Anc F L) e.2
  · omega
  have want : e.2 ∈ wants F L := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,by omega⟩,by omega⟩
  obtain ⟨a,ma,mk⟩ := cut _ want
  have strict : BKW.degR (rest F L R) e.2 < BKW.degR (E F L) e.2 := by
    apply card_lt_card
    refine ⟨sub,?_⟩
    intro inc
    have mem : (a,e.2) ∈ rest F L R := (mem_filter.mp (inc (mem_filter.mpr ⟨ma,rfl⟩))).1
    exact (mem_filter.mp mem).2 mk
  omega


theorem PartialRows.repair (q : PartialRows F L c R) (small : (hidden F L).card ≤ 1)
    (enough : ∀ a ∈ L, 6 ≤ 2*r F L a + (R a).card)
    {V : Point → Board} (alt : PartialRows F L c V)
    (offer : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked V (a,x)) :
    ∃ B, PartialRows F L c B ∧ (∀ a ∈ L, 6 ≤ 2*r F L a + (B a).card) ∧
      ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked B (a,x) := by
  by_cases ok : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked R (a,x)
  · exact ⟨R,q,enough,ok⟩
  push Not at ok
  obtain ⟨x,hx,miss⟩ := ok
  obtain ⟨a,m,b,h⟩ := offer _ hx
  have fresh (i) (hi : i ∈ L) : ¬marked R (i,x) := by
    rintro ⟨k,v⟩
    exact miss i (q.valid i hi _ v).1 ⟨k,v⟩
  obtain ⟨B,r,hb,le⟩ := q.trade m (alt.valid _ (mem_E.mp m).1 (x,b) h).2 fresh
  refine ⟨B,r,fun i hi => (enough i hi).trans (Nat.add_le_add_left (le i hi) _),?_⟩
  intro y hy
  rw [card_le_one.mp small y (mem_filter.mp hy).1 x (mem_filter.mp hx).1]
  exact ⟨a,m,hb⟩

end EFL13M33Three.QuadNine
