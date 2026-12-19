module
public import EFL13.M33Three.QuadNineThreeLists
@[expose] public section
namespace EFL13M33Three.QuadNine.ThreeShort
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}

def Shape (P : Order4 F L) := ∀ i, (P.R i).card = if 1 ≤ i then 3 else 4
structure Setup (F : Finset Line) (L : Line) where
  S : Quad F L
  P : Order4 F L
  lengths : Shape P
  p : Lab
  u : Shade
  lab : Set.InjOn p (↑(outside L) : Set Point)
  rain : ∀ i, Rainbow p u (P.R i)
  H : Line → Fin 4
  proper : OutsideProper F L H

namespace Setup
theorem make (S : Quad F L) (P : Order4 F L) (l : Shape P)
    (H : Line → Fin 4) (good : OutsideProper F L H) : Nonempty (Setup F L) := by
  obtain ⟨p,u,ok⟩ := (nineBank S.nine).reduce S.nine P.R (P.edge S)
    (P.apart S (by decide)) (P.apart S (by decide))
  exact ⟨⟨S,P,l,p,u,ok.lab,ok.rain,H,good⟩⟩
variable (B : Setup F L)
def anchor (i : Fin 4) := (B.P.anchor i).val
def gap (i : Fin 4) := outside L \ support (B.P.R i)
def base := combined F L B.p B.u B.H
def opts (x : Point) (i : Fin 4) :=
  univ \ (cols F L B.base (B.anchor i) ∪ cols F L B.base x)
theorem gapCard (i : Fin 4) : (B.gap i).card = if i < 1 then 1 else 3 := by
  have g := B.P.edge B.S i
  rw [gap,card_sdiff_of_subset g.subset,B.S.nine,g.card,B.lengths]
  split_ifs <;> omega
def bad (x : Point) := (thru (outer F L) x).image B.H
def highs (x : Point) := (univ \ B.bad x).image high
def palette := univ.image high
theorem badSize (x : Point) : (B.bad x).card = deg (outer F L) x :=
  card_image_of_injOn (by
    intro M m N n eq
    obtain ⟨g,t⟩ := mem_thru.mp m
    obtain ⟨u,v⟩ := mem_thru.mp n
    by_contra ne
    exact B.proper M g N u ne (not_disjoint_iff.mpr ⟨x,t,v⟩) eq)
theorem highsSize (x : Point) : (B.highs x).card + deg (outer F L) x = 4 := by
  rw [highs,card_image_of_injective _ high_inj,← B.badSize x,
    card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
theorem highList (x : Point) (i : Fin 4) : B.highs x ⊆ B.opts x i := by
  intro c h
  obtain ⟨j,m,rfl⟩ := mem_image.mp h
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hit
  rcases mem_union.mp hit with left|right
  · obtain ⟨M,mem,eq⟩ := mem_image.mp left
    have off : M ∉ outer F L := fun o =>
      (mem_sdiff.mp (exteriorSub o (mem_thru.mp mem).2)).2 (B.P.anchor i).property
    rw [base,combined,ite_eq_right off] at eq
    exact away _ _ _ _ _ eq.symm
  obtain ⟨M,mem,eq⟩ := mem_image.mp right
  unfold base combined at eq
  split at eq
  · next o =>
      exact (mem_sdiff.mp m).2
        (mem_image.mpr ⟨M,mem_thru.mpr ⟨o,(mem_thru.mp mem).2⟩,high_inj eq⟩)
  exact away _ _ _ _ _ eq.symm

theorem anchorBound (i : Fin 4) :
    (cols F L B.base (B.anchor i)).card ≤ (if 1 ≤ i then 3 else 4) + 1 := by
  rw [← B.lengths, B.P.size B.S]
  exact cols_left B.base (B.P.anchor i).property

theorem listSize (hx : x ∈ outside L) (i) :
    deg (outer F L) x + (if 1 ≤ i then 1 else 0) ≤ (B.opts x i).card := by
  have n := B.S.degree x hx
  have cap := B.anchorBound i
  have right : (cols F L B.base x).card ≤ deg (Vacancy.core F L) x := by
    apply card_image_le.trans
    apply card_le_card
    intro N m
    obtain ⟨v,t⟩ := mem_thru.mp m
    apply mem_thru.mpr
    refine ⟨?_,t⟩
    rcases hp_cases v with eq|a|o
    · exact ((mem_sdiff.mp hx).2 (eq ▸ t)).elim
    · exact mem_union_left _ a
    · exact mem_union_right _ o
  have u := card_union_le (cols F L B.base (B.anchor i)) (cols F L B.base x)
  rw [opts,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  split_ifs at * <;> omega
theorem lowOff (c : Shade) : low c ∉ palette := by
  intro h
  obtain ⟨j,_,eq⟩ := mem_image.mp h
  exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq


theorem enough (i) (x) (m : x ∈ B.gap i) : budget i ≤ (B.opts x i).card := by
  have lo := B.listSize (mem_sdiff.mp m).1 i
  have hi := card_le_card (B.highList x i)
  have size := B.highsSize x
  unfold budget
  split_ifs at * <;> omega
def lists : Lists := ⟨B.gap,fun i x => B.opts x i,B.gapCard,B.enough⟩
theorem oneRow (all : ∀ i, x ∈ B.gap i) (sub : e ⊆ outside L)
    (two : e.card = 2) (xe : x ∈ e) :
    ∃ i, ∀ f ∈ B.P.R i, middle B.p f ≠ middle B.p e := by
  by_contra! h
  choose f mf cf using h
  have inj : Function.Injective f := by
    intro i j eq
    by_contra d
    exact disjoint_left.mp (B.P.apart B.S d) (mf i) (eq.symm ▸ mf j)
  let A := univ.image f
  have no : e ∉ A := by
    intro p
    obtain ⟨i,_,rfl⟩ := mem_image.mp p
    exact (mem_sdiff.mp (all i)).2 (mem_biUnion.mpr ⟨_,mf i,xe⟩)
  let R := insert e A
  have size : R.card = 5 := by
    rw [show R = insert e A from rfl,card_insert_of_notMem no,
      show A = univ.image f from rfl,card_image_of_injective _ inj]
    decide
  have prop (w) (m : w ∈ R) :
      w ⊆ outside L ∧ w.card = 2 ∧ middle B.p w = middle B.p e := by
    rcases mem_insert.mp m with rfl|a
    · exact ⟨sub,two,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    have r := B.P.edge B.S i
    exact ⟨r.inside _ (mf i),r.size _ (mf i),cf i⟩
  have dis : (↑R : Set Line).PairwiseDisjoint id := by
    intro u m v n ne
    obtain ⟨s,a,b⟩ := prop u m
    obtain ⟨t,c,d⟩ := prop v n
    exact disjoint_left.mpr fun _ l r => ne (mid_separate B.lab s t a c l r (b.trans d.symm))
  have large : (R.biUnion id).card = 10 := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _w ∈ R, 2 := sum_congr rfl fun w m => (prop w m).2.1
      _ = 10 := by simp [size]
  have cap := card_le_card (show R.biUnion id ⊆ outside L by
    intro y m
    obtain ⟨w,n,g⟩ := mem_biUnion.mp m
    exact (prop w n).1 g)
  rw [large,B.S.nine] at cap
  contradiction

def neighbours (F : Finset Line) (L : Line) (x : Point) :=
  (thru (outer F L) x).biUnion (fun M => M.erase x)
include B in
theorem countNeighbours (x : Point) :
    (neighbours F L x).card = 2 * deg (outer F L) x := by
  have dis : (↑(thru (outer F L) x) : Set Line).PairwiseDisjoint (fun M => M.erase x) := by
    intro M m N n ne
    obtain ⟨g,t⟩ := mem_thru.mp m
    obtain ⟨h,u⟩ := mem_thru.mp n
    refine disjoint_left.mpr fun y w z => ?_
    exact ne (B.S.g.eq (mem_filter.mp (mem_filter.mp g).1).1
      (mem_filter.mp (mem_filter.mp h).1).1 (mem_erase.mp w).1 (mem_erase.mp w).2 t
      (mem_erase.mp z).2 u)
  rw [neighbours,card_biUnion dis]
  calc
    _ = ∑ _M ∈ thru (outer F L) x, 2 := by
      apply sum_congr rfl
      intro M m
      obtain ⟨g,t⟩ := mem_thru.mp m
      rw [card_erase_of_mem t,(mem_filter.mp g).2]
    _ = _ := by simp [deg,mul_comm]

theorem partner (m : y ∈ neighbours F L x) :
    ({x,y} : Line) ⊆ outside L ∧ ({x,y} : Line).card = 2 ∧ y ≠ x ∧
    low (middle B.p {x,y}) ∉ cols F L B.base x := by
  obtain ⟨M,n,h⟩ := mem_biUnion.mp m
  obtain ⟨g,t⟩ := mem_thru.mp n
  obtain ⟨ne,w⟩ := mem_erase.mp h
  have sub : ({x,y} : Line) ⊆ M := by
    intro i p
    simp only [mem_insert,mem_singleton] at p
    rcases p with rfl|rfl <;> assumption
  have two : ({x,y} : Line).card = 2 := by simp [ne.symm]
  exact ⟨sub.trans (exteriorSub g),two,ne,B.S.missing B.lab (by simp) two g sub⟩

def shades (x : Point) := (neighbours F L x).image (fun y => middle B.p {x,y})
theorem shadeCount (x : Point) : (B.shades x).card = 2 * deg (outer F L) x := by
  rw [shades,← B.countNeighbours]
  apply card_image_of_injOn
  intro i m j n eq
  obtain ⟨s,a,h,_⟩ := B.partner m
  obtain ⟨t,b,_,_⟩ := B.partner n
  have same := mid_separate B.lab s t a b (show x ∈ ({x,i} : Line) by simp) (by simp) eq
  have w : i ∈ ({x,j} : Line) := same ▸ (show i ∈ ({x,i} : Line) by simp)
  exact mem_singleton.mp ((mem_insert.mp w).resolve_left h)
theorem extras (all : ∀ i, x ∈ B.gap i) :
    ((B.shades x).erase B.u).image low ⊆ univ.biUnion (B.opts x) := by
  intro c v
  obtain ⟨z,k,rfl⟩ := mem_image.mp v
  obtain ⟨ne,h⟩ := mem_erase.mp k
  obtain ⟨y,m,rfl⟩ := mem_image.mp h
  obtain ⟨s,t,_,free⟩ := B.partner m
  obtain ⟨i,n⟩ := B.oneRow all s t (by simp)
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro hit
  rcases mem_union.mp hit with a|b
  · obtain ⟨M,w,eq⟩ := mem_image.mp a
    obtain ⟨g,u⟩ := mem_thru.mp w
    unfold base combined at eq
    split at eq
    · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
    have d := low_inj eq
    by_cases q : M = L
    · simp only [q,↓reduceIte] at d
      exact ne d.symm
    simp only [q,↓reduceIte] at d
    exact n _ (hitAnchor g q (B.P.anchor i).property u) d
  exact free b

theorem four (all : ∀ i, x ∈ B.gap i) : 4 ≤ (univ.biUnion (B.opts x)).card := by
  let W := ((B.shades x).erase B.u).image low
  have dis : Disjoint W (B.highs x) := by
    refine disjoint_left.mpr fun c m n => ?_
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    exact lowOff z (image_subset_image (subset_univ _) n)
  have incl : W ∪ B.highs x ⊆ univ.biUnion (B.opts x) :=
    union_subset (B.extras all) (fun _ m => mem_biUnion.mpr ⟨0,mem_univ _,B.highList x 0 m⟩)
  apply le_trans _ (card_le_card incl)
  rw [card_union_of_disjoint dis,show W = _ from rfl,card_image_of_injective _ low_inj]
  have h := B.highsSize x
  have n := pred_card_le_card_erase (s := B.shades x) (a := B.u)
  rw [B.shadeCount] at n
  omega

theorem hall (U : Finset (Fin 4)) (s : ∀ i ∈ U, x ∈ B.gap i) :
    U.card ≤ (U.biUnion (B.opts x)).card := by
  have le (i) (m : i ∈ U) : budget i ≤ (U.biUnion (B.opts x)).card :=
    (B.enough i x (s i m)).trans (card_le_card (show B.opts x i ⊆ U.biUnion (B.opts x)
      from fun _ h => mem_biUnion.mpr ⟨i,m,h⟩))
  by_cases big : 4 ≤ U.card
  · have eq : U = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];exact big)
    subst U
    rw [card_univ,Fintype.card_fin]
    exact B.four (fun i => s i (mem_univ _))
  by_cases mid : ∃ i ∈ U, 1 ≤ i
  · obtain ⟨i,m,h⟩ := mid
    have q := le i m
    rw [budget,ite_eq_right (not_lt.mpr h)] at q
    omega
  push Not at mid
  have sub : U ⊆ ({0,1} : Finset (Fin 4)) := by
    intro i m
    have := mid i m
    simp only [mem_insert,mem_singleton]; omega
  have ub := (card_le_card sub).trans (show ({0,1} : Finset (Fin 4)).card ≤ 2 by decide)
  rcases U.eq_empty_or_nonempty with rfl|⟨i,m⟩
  · simp
  exact ub.trans (by simpa only [budget,ite_eq_left (mid i m)] using le i m)


def Double (P : Order4 F L) : Prop :=
  ∃ x y : Point, x ≠ y ∧ (∀ i, x ∈ outside L \ support (P.R i)) ∧
    ∀ i : Fin 4, 1 ≤ i → y ∈ outside L \ support (P.R i)

theorem solved (avoid : ¬Double B.P) : B.lists.solved := by
  by_cases meet : ∃ x, ∀ i, x ∈ B.lists.G i
  · obtain ⟨x,h⟩ := meet
    have few (y) (ne : y ≠ x) : (B.lists.idx y).card ≤ 2 := by
      have off : y ∉ B.lists.G 0 := fun m => ne (B.lists.single (by decide) m (h 0))
      have sub : B.lists.idx y ⊆ ({1,2,3} : Finset (Fin 4)) := by
        intro i m
        have nz : i ≠ 0 := fun e => off (e ▸ (mem_filter.mp m).2)
        simp only [mem_insert,mem_singleton]; omega
      by_contra! big
      have eq := eq_of_subset_of_card_le sub (by rw [show ({1,2,3} : Finset (Fin 4)).card = 3 by decide]; omega)
      apply avoid
      refine ⟨x,y,ne.symm,h,fun i l => ?_⟩
      have m : i ∈ B.lists.idx y := by rw [eq];simp only [mem_insert,mem_singleton];omega
      exact (mem_filter.mp m).2
    obtain ⟨c,inj,v⟩ := Fork.matchOn univ (B.opts x)
      (fun V _ => B.hall V (fun i _ => h i))
    exact B.lists.together h few c (fun i _ => v i (mem_univ _))
      (fun i j _ _ => inj (mem_univ i) (mem_univ j))
  exact B.lists.separate meet
theorem cross {a : Point} (m : (a,x) ∈ E F L) : x ∈ B.gap (B.P.index a) := by
  obtain ⟨ha,hx,p⟩ := mem_E.mp m
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,?_⟩
  unfold Order4.R
  rw [B.P.back a ha]
  intro hit
  obtain ⟨t,n,k⟩ := mem_biUnion.mp hit
  obtain ⟨M,h,rfl⟩ := mem_image.mp n
  obtain ⟨u,b⟩ := mem_thru.mp h
  have same := B.S.g.eq (mem_filter.mp u).1 p (show a ≠ x from fun d => hx (d ▸ ha))
    b (mem_sdiff.mp k).1 (by simp) (by simp)
  have size := (B.S.anc u).2.2
  rw [same] at size
  have sub : ({a,x} : Line) \ L ⊆ {x} := by
    intro y h
    obtain ⟨v,d⟩ := mem_sdiff.mp h
    exact (mem_insert.mp v).resolve_left (fun eq => d (eq.symm ▸ ha))
  have cap := card_le_card sub
  rw [size,card_singleton] at cap
  contradiction


include B in
theorem complete (avoid : ¬Double B.P) : Colorable F := by
  obtain ⟨f,ok,left,right⟩ := B.solved avoid
  have rb (a) (ha : a ∈ L) : Rainbow B.p B.u (pairsAt F L a) := by
    simpa only [Order4.R,B.P.back a ha] using B.rain (B.P.index a)
  refine Vacancy.finish B.S.g B.S.hl B.base
    (fun _ m _ n ne hit => B.S.combine B.lab rb B.proper m n ne hit)
    (fun e => f (B.P.index e.1) e.2) ?_ ?_
  · rintro ⟨a,x⟩ m
    have v : f (B.P.index a) x ∈ B.opts x (B.P.index a) := ok _ _ (B.cross m)
    simpa only [opts,anchor,B.P.back a (mem_E.mp m).1] using v
  rintro ⟨a,x⟩ m ⟨b,y⟩ n ne hit eq
  have g := B.cross m
  have h := B.cross n
  change f (B.P.index a) x = f (B.P.index b) y at eq
  change a = b ∨ x = y at hit
  apply ne
  rcases hit with rfl|rfl
  · exact Prod.ext rfl (left _ g h eq)
  exact Prod.ext (B.P.unique (mem_E.mp m).1 (mem_E.mp n).1 (right x _ _ g h eq)) rfl
end Setup


theorem color (S : Quad F L) (P : Order4 F L) (l : Shape P)
    (H : Line → Fin 4) (good : OutsideProper F L H) (avoid : ¬Setup.Double P) :
    Colorable F := by
  obtain ⟨B,hp⟩ : ∃ B : Setup F L, B.P = P := by
    obtain ⟨p,u,ok⟩ := (nineBank S.nine).reduce S.nine P.R (P.edge S)
      (P.apart S (by decide)) (P.apart S (by decide))
    exact ⟨⟨S,P,l,p,u,ok.lab,ok.rain,H,good⟩,rfl⟩
  apply B.complete
  rwa [hp]

end EFL13M33Three.QuadNine.ThreeShort
