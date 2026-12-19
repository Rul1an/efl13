module
public import EFL13.M33Three.QuadNineSend
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3200000
variable {F : Finset Line} {L : Line}
def Relaxed (F : Finset Line) (L : Line) :=
  ∀ e ∈ E F L, 5 + deg (outer F L) e.2 ≤ 2*r F L e.1 ∧
    deg (outer F L) e.2 ≤ max 1 (deg (Anc F L) e.2)

theorem Quad.relaxedTwo (S : Quad F L) (cap : Relaxed F L) (x : Point) :
    deg (outer F L) x ≤ 2 := by
  by_contra! h
  obtain ⟨M,hm⟩ := card_pos.mp (show 0 < (thru (outer F L) x).card from lt_trans (by decide : 0 < 2) h)
  obtain ⟨m,xm⟩ := mem_thru.mp hm
  have hx : x ∈ outside L := mem_sdiff.mpr ⟨mem_univ _,fun xl =>
    disjoint_left.mp (mem_filter.mp (mem_filter.mp m).1).2 xm xl⟩
  have left := S.rightLower x hx
  have degBound := S.degree x hx
  have both : deg (Anc F L) x + deg (outer F L) x ≤ deg (Vacancy.core F L) x := by
    unfold deg
    have d : Disjoint (thru (Anc F L) x) (thru (outer F L) x) :=
      disjoint_filter_filter (anc_disjoint_out.mono_right (filter_subset _ _))
    rw [← card_union_of_disjoint d]
    apply card_le_card
    intro N n
    rcases mem_union.mp n with a|b
    · exact mem_thru.mpr ⟨mem_union_left _ (mem_thru.mp a).1,(mem_thru.mp a).2⟩
    · exact mem_thru.mpr ⟨mem_union_right _ (mem_filter.mp (mem_thru.mp b).1).1,(mem_thru.mp b).2⟩
  have pos : 0 < BKW.degR (E F L) x := by omega
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨mem,eq⟩ := mem_filter.mp he
  have c := (cap e mem).2
  rw [eq] at c
  omega

theorem Quad.sufficient (S : Quad F L) (test : Relaxed F L) {R : Point → Board}
    (cut : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked R (a,x)) :
    Room F L (outer F L) R := by
  intro e he
  have m : (e.1,e.2) ∈ E F L := (mem_filter.mp he).1
  obtain ⟨hl,hx,_⟩ := mem_E.mp m
  have l := S.exactLeft hl
  have ab := test e m
  have left : BKW.degL (rest F L R) e.1 ≤ BKW.degL (E F L) e.1 :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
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

theorem Quad.relaxed (S : Quad F L) (test : Relaxed F L) : Colorable F := by
  have rows (a) (ha : a ∈ L) : 3 ≤ r F L a := by
    by_contra! h
    have size := S.exactLeft ha
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < BKW.degL (E F L) a by omega)
    obtain ⟨m,eq⟩ := mem_filter.mp he
    have bound := (test e m).1
    rw [eq] at bound
    omega
  obtain ⟨p,u,lab,rb,protect⟩ := S.reserve rows
  obtain ⟨H,proper⟩ := triples4 (outer F L) (fun _ m => (mem_filter.mp m).2) (S.relaxedTwo test)
  obtain ⟨R,q,cut⟩ := S.dispatch lab protect H
  refine q.complete S.g S.hl (fun _ m _ n ne touch => S.combine lab rb proper m n ne touch)
    (filter_subset _ _) ?_ (S.sufficient test cut)
  intro M _ i eq
  by_contra no
  change M ∉ outer F L at no
  rw [combined,ite_eq_right no] at eq
  exact away i _ _ _ _ eq.symm

theorem Quad.disjointOuter (S : Quad F L)
    (many : ∀ a ∈ L, 3 ≤ r F L a)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N) :
    Colorable F := by
  apply S.relaxed
  intro e he
  have ha := (mem_E.mp (show (e.1,e.2) ∈ E F L from he)).1
  have big := many e.1 ha
  have bd : deg (outer F L) e.2 ≤ 1 := by
    apply card_le_one.mpr
    intro M m N n
    obtain ⟨i,x⟩ := mem_thru.mp m
    obtain ⟨j,y⟩ := mem_thru.mp n
    by_contra ne
    exact disjoint_left.mp (dis M i N j ne) x y
  omega

end EFL13M33Three.QuadNine
