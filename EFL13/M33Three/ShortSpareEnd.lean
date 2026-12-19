module
public import EFL13.M33Three.ShortSpareCount
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x y : P}

theorem spareCover (lin : Linear Q) (cov : Covers Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (top : ∀ p, degree Q p ≤ 3)
    (lo : 11 ≤ count Q 3) (xy : x ≠ y) (dx : degree Q x = 0) (dy : degree Q y = 1) :
    Colorable Q := by
  obtain ⟨t,v,vx,_,dv,rest⟩ := spareCount top lo xy dx dy
  rcases six_or_colour lin sz cap top lo (by omega) with done|⟨six,_⟩
  · exact done
  obtain ⟨c,ok,small⟩ := balance (by omega : count Q 3 ≤ 12) six
  obtain ⟨i,j,z,ij,iz,jz,iy,jy,zy,fi,fj⟩ := sparePair ok t.le dy
  obtain ⟨f,inj,all,fz,good⟩ := spareStar top lo dx dy small zy
  obtain ⟨b,hb,trace⟩ := tracedGifts ok f good
  let H := tri Q ∪ moved Q x f
  let R := pairs Q \ moved Q x f
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have dis : Disjoint H R := by
    apply disjoint_left.mpr
    intro T ht hr
    obtain ⟨p,m⟩ := mem_sdiff.mp hr
    have := (mem_filter.mp ((mem_union.mp ht).resolve_right m)).2
    have := (mem_filter.mp p).2
    omega
  obtain ⟨by',ny⟩ := spareDegree lin cov cap dx (f:=f) xy.symm (by omega)
    (mem_image.mpr ⟨z,mem_univ _,fz⟩)
  obtain ⟨bv,nv⟩ := spareDegree lin cov cap dx (f:=f) vx (by omega)
    (all (mem_filter.mpr ⟨mem_univ _,dv⟩))
  have si := spareOfTrace trace inj xy fz iz iy fi
  have sj := spareOfTrace trace inj xy fz jz jy fj
  obtain ⟨F,S,u,sub,eq,valid,limit⟩ := spendTwo pair dis hb ij si sj (by unfold R; omega)
  have decrease (p) : d S p ≤ d (pairs Q \ moved Q x f) p := card_le_card (filter_subset_filter _ sub)
  have tail (p) (px : p ≠ x) (py : p ≠ y) (pv : p ≠ v) : d S p ≤ 6 := by
    have k := rest p px py pv
    have le : d S p ≤ (atPt (pairs Q) p).card :=
      card_le_card (filter_subset_filter _ (sub.trans sdiff_subset))
    have := pairs_bound lin p (by omega)
    omega
  have bound (p) : d S p ≤ 7 := by
    by_cases px : p = x
    · subst p; exact (decrease _).trans (left Q x inj)
    by_cases py : p = y
    · subst p; exact limit
    by_cases pv : p = v
    · subst p; exact (decrease _).trans (by omega)
    exact (tail _ px py pv).trans (by decide)
  have either (p q : P) (dp : d S p = 7) (dq : d S q = 7) (e : ({p,q} : Line) ∈ S) :
      p = y ∨ p = v := by
    by_contra! h
    have px : p = x := by by_contra n; have := tail p n h.1 h.2; omega
    subst p
    have qx : q ≠ x := by
      rintro rfl
      have := pair _ (sub e)
      simp at this
    have qy : q ≠ y := fun a => ny (sub (a ▸ e))
    have qv : q ≠ v := fun a => nv (sub (a ▸ e))
    have := tail q qx qy qv
    omega
  have th : Thin S := by
    intro p q r hp hq hr pq pr
    have a := either p q hp hq pq
    have d := either q p hq hp (by rw [pair_comm]; exact pq)
    have g := either r p hr hp (by rw [pair_comm]; exact pr)
    have ne (s) (e : ({p,s} : Line) ∈ S) : p ≠ s := by
      rintro rfl
      have := pair _ (sub e)
      simp at this
    have := ne _ pq
    have := ne _ pr
    grind
  obtain ⟨w,hw,_⟩ := last (fun _ m => pair _ (sub m)) bound th u valid
  rw [eq] at hw
  have incl : Q ⊆ H ∪ R := by
    intro T ht
    by_cases two : T.card = 2
    · by_cases m : T ∈ moved Q x f
      · exact mem_union_left _ (mem_union_right _ m)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,two⟩,m⟩)
    have := sz T ht
    have := cap T ht
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,by omega⟩))
  refine ⟨fun T => w T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ h
  exact ne (Subtype.ext (hw p (mem_filter.mpr ⟨incl A.property,hp⟩)
    (mem_filter.mpr ⟨incl B.property,hq⟩) h))
end EFL13M33Three.Outside.Regular.Walk
