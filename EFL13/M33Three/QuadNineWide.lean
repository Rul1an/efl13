module
public import EFL13.M33Three.QuadNineFlex
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
variable {F : Finset Line} {L : Line}
theorem Quad.crossTwo (S : Quad F L) (cap : ∀ e ∈ E F L, deg (outer F L) e.2 ≤ max 1 (deg (Anc F L) e.2)) (x : Point) :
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
  have c := cap e mem
  rw [eq] at c
  omega


theorem Quad.wide (S : Quad F L)
    (many : ∀ a ∈ L, 3 ≤ r F L a)
    (cap : ∀ e ∈ E F L, deg (outer F L) e.2 ≤ max 1 (deg (Anc F L) e.2)) :
    Colorable F := by
  obtain ⟨p,u,lab,rb,protect⟩ := S.reserve many
  have low := S.crossTwo cap
  obtain ⟨H,proper⟩ := triples4 (outer F L) (fun _ m => (mem_filter.mp m).2) low
  let C := combined F L p u H
  have only (M) (_m : M ∈ Hp F L) (i) (eq : C M = high i) : M ∈ outer F L := by
    by_contra no
    unfold C at eq
    rw [combined,ite_eq_right no] at eq
    exact away i _ _ _ _ eq.symm
  obtain ⟨V,v,offer⟩ := S.dispatch lab protect H
  let R (a : Point) := (V a).filter (fun z => z.1 ∈ hidden F L)
  have incl (a) : R a ⊆ V a := filter_subset _ _
  have q : PartialRows F L C R := by
    refine ⟨fun a ha z hz => v.valid _ ha z (incl a hz),?_,?_,?_⟩
    · exact fun a ha x hx y hy => v.points a ha (incl a hx) (incl a hy)
    · exact fun a ha x hx y hy => v.shades a ha (incl a hx) (incl a hy)
    · exact fun a ha b hb z m n => v.separate a ha b hb z (incl a m) (incl b n)
  have restricted (e) (_m : e ∈ E F L) (mk : marked R e) : e.2 ∈ hidden F L := by
    obtain ⟨_,i⟩ := mk
    exact (mem_filter.mp i).2
  have cut (x) (hx : x ∈ wants F L) : ∃ a, (a,x) ∈ E F L ∧ marked R (a,x) := by
    obtain ⟨a,m,b,h⟩ := offer x hx
    exact ⟨a,m,b,mem_filter.mpr ⟨h,(mem_filter.mp hx).1⟩⟩
  apply q.flex S.g S.hl (fun _ m _ n ne touch => S.combine lab rb proper m n ne touch)
  intro e he
  have m : (e.1,e.2) ∈ E F L := (mem_filter.mp he).1
  obtain ⟨hl,hx,_⟩ := mem_E.mp m
  have sub : (rest F L R).filter (fun d => d.2 = e.2) ⊆
      (E F L).filter (fun d => d.2 = e.2) := filter_subset_filter _ (filter_subset _ _)
  have right : BKW.degR (rest F L R) e.2 ≤ BKW.degR (E F L) e.2 := card_le_card sub
  have bd := right_budget S.g hx
  rw [S.four] at bd
  change BKW.degR (E F L) e.2 + deg (Anc F L) e.2 ≤ 4 at bd
  have highBound : 4 ≤ (flexible F L C R e).card + deg (outer F L) e.2 :=
    flexHigh (filter_subset _ _) only e he
  have two := low e.2
  have aa := cap e m
  have large := many _ hl
  have left : BKW.degL (rest F L R) e.1 ≤ BKW.degL (E F L) e.1 :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have exactL := S.exactLeft hl
  by_cases double : deg (outer F L) e.2 = 2
  · by_cases limited : BKW.degL (rest F L R) e.1 ≤ 2
    · omega
    have clean (d) (hd : d ∈ E F L) (hit : d.1 = e.1 ∨ d.2 = e.2) : ¬marked R d := by
      intro painted
      rcases hit with a|x
      · have strict : BKW.degL (rest F L R) e.1 < BKW.degL (E F L) e.1 := by
          apply card_lt_card
          refine ⟨filter_subset_filter _ (filter_subset _ _),?_⟩
          intro inc
          have mem : d ∈ rest F L R := (mem_filter.mp (inc (mem_filter.mpr ⟨hd,a⟩))).1
          exact (mem_filter.mp mem).2 painted
        omega
      · have hiddenAt := (mem_filter.mp (restricted d hd painted)).2
        rw [x] at hiddenAt
        omega
    have long := S.flexFull C e m clean
    omega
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


end EFL13M33Three.QuadNine
