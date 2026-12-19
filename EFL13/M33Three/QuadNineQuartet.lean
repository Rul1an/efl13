module
public import EFL13.M33Three.QuadNineForkHall
public import EFL13.M33Three.QuadNineFourteenSplit
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}

structure Setup (F : Finset Line) (L : Line) where
  S : Quad F L
  P : Order4 F L
  rlen : ℕ
  bound : rlen ≤ 2
  lengths : ∀ i, (P.R i).card = if i = 3 then rlen else 4
  p : Lab
  u : Shade
  lab : Set.InjOn p (↑(outside L) : Set Point)
  rain : ∀ i, Rainbow p u (P.R i)
  H : Line → Fin 4
  pin : Set.InjOn H (↑(outer F L) : Set Line)

namespace Setup
theorem make (S : Quad F L) (P : Order4 F L) (rlen : ℕ) (bound : rlen ≤ 2)
    (l : ∀ i, (P.R i).card = if i = 3 then rlen else 4) (t : (outer F L).card ≤ 4) :
    Nonempty (Setup F L) := by
  classical
  obtain ⟨p,u,ok⟩ := (nineBank S.nine).reduce S.nine P.R (P.edge S)
    (P.apart S (by decide)) (P.apart S (by decide))
  let g := Fintype.equivFin (↥(outer F L))
  have cap : Fintype.card ↥(outer F L) ≤ 4 := by rwa [Fintype.card_coe]
  let H (e : Line) : Fin 4 := if h : e ∈ outer F L then Fin.castLE cap (g ⟨e,h⟩) else 3
  refine ⟨⟨S,P,rlen,bound,l,p,u,ok.lab,ok.rain,H,?_⟩⟩
  intro e he f hf eq
  have a : e ∈ outer F L := he
  have b : f ∈ outer F L := hf
  simp only [H,dite_eq_left a,dite_eq_left b] at eq
  exact congrArg Subtype.val (g.injective (show g ⟨e,a⟩ = g ⟨f,b⟩ from Fin.ext (congrArg (fun j : Fin 4 => j.val) eq)))

variable (B : Setup F L)
def anchor (i : Fin 4) := (B.P.anchor i).val
def gap (i : Fin 4) := outside L \ support (B.P.R i)
def base := combined F L B.p B.u B.H
def opts (x : Point) (i : Fin 4) :=
  univ \ (cols F L B.base (B.anchor i) ∪ cols F L B.base x)
def tag (x y : Point) : Shade := B.p y - B.p x
def scale (x : Point) (b : Shade) : Shade := (b - B.p x) + (b - B.p x)
def edge (x : Point) (e : Line) := e.image (B.tag x)
def grid (x : Point) (i : Fin 4) := (B.P.R i).image (B.edge x)
theorem gapCard (i : Fin 4) : (B.gap i).card = if i = 3 then 9 - 2*B.rlen else 1 := by
  have g := B.P.edge B.S i
  rw [gap,card_sdiff_of_subset g.subset,B.S.nine,g.card,B.lengths]
  split <;> omega

theorem tagInj (x : Point) : Set.InjOn (B.tag x) (↑(outside L) : Set Point) := by
  intro i hi j hj h
  exact B.lab hi hj (sub_left_inj.mp h)
theorem tagZero (x : Point) : B.tag x x = 0 := sub_self _
theorem scaleInj (x : Point) : Function.Injective (B.scale x) := by
  have dbl : ∀ a b : Shade, a+a=b+b → a=b := by decide +kernel
  intro a b eq
  exact sub_left_inj.mp (dbl _ _ eq)
theorem scaleBoth (x y : Point) (h : x ≠ y) :
    B.scale x (middle B.p {x,y}) = B.tag x y := by
  have t : ∀ a b c : Shade, c.val = (5*(a.val+b.val))%9 → (c-a)+(c-a) = b-a := by decide +kernel
  exact t _ _ _ (middle_pair B.p h)
theorem edgeTwo (x : Point) (sub : e ⊆ outside L) (two : e.card = 2) :
    (B.edge x e).card = 2 :=
  (card_image_of_injOn (fun _ m _ n => B.tagInj x (sub m) (sub n))).trans two
theorem edgeInk (x : Point) (sub : e ⊆ outside L) (two : e.card = 2) :
    ink (B.edge x e) = B.scale x (middle B.p e) := by
  obtain ⟨r,s,ne,rfl⟩ := card_eq_two.mp two
  have diff : B.tag x r ≠ B.tag x s := fun eq => ne (B.tagInj x (sub (by simp)) (sub (by simp)) eq)
  rw [edge,image_insert,image_singleton,pairInk diff]
  have t : ∀ a b c : Shade, c.val = (5*(a.val+b.val))%9 → a+b = c+c := by decide +kernel
  unfold tag scale
  rw [sub_add_sub_comm,sub_add_sub_comm,t _ _ _ (middle_pair B.p ne)]
theorem edgeInj (x : Point) (s : e ⊆ outside L) (t : f ⊆ outside L)
    (h : B.edge x e = B.edge x f) : e = f := by
  have aux {a b : Line} (p : a ⊆ outside L) (q : b ⊆ outside L)
      (g : B.edge x a = B.edge x b) : a ⊆ b := by
    intro w m
    obtain ⟨v,n,eq⟩ := mem_image.mp (show B.tag x w ∈ B.edge x b from g ▸ mem_image_of_mem _ m)
    exact B.tagInj x (q n) (p m) eq ▸ n
  exact Subset.antisymm (aux s t h) (aux t s h.symm)
end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

def tri (x : Point) (j : Fin 3) := B.grid x j.castSucc
theorem gridTwo (x : Point) (i) (t) (m : t ∈ B.grid x i) : t.card = 2 := by
  obtain ⟨e,g,rfl⟩ := mem_image.mp m
  exact B.edgeTwo x ((B.P.edge B.S i).inside e g) ((B.P.edge B.S i).size e g)
theorem gridOff (m : x ∈ B.gap i) (t) (n : t ∈ B.grid x i) : (0 : Shade) ∉ t := by
  obtain ⟨hx,v⟩ := mem_sdiff.mp m
  obtain ⟨e,g,rfl⟩ := mem_image.mp n
  intro eq
  obtain ⟨y,h,hy⟩ := mem_image.mp eq
  have t := B.tagInj x ((B.P.edge B.S i).inside e g h) hx (hy.trans (B.tagZero x).symm)
  exact v (mem_biUnion.mpr ⟨e,g,show x ∈ e from t ▸ h⟩)
theorem gridApart (x : Point) (d : i ≠ j) : Disjoint (B.grid x i) (B.grid x j) := by
  refine disjoint_left.mpr fun t m n => ?_
  obtain ⟨e,g,rfl⟩ := mem_image.mp m
  obtain ⟨f,h,eq⟩ := mem_image.mp n
  have u := B.edgeInj x ((B.P.edge B.S j).inside f h) ((B.P.edge B.S i).inside e g) eq
  exact disjoint_left.mp (B.P.apart B.S d) g (u ▸ h)
theorem gridMatching (x : Point) (i) : (↑(B.grid x i) : Set Edge).PairwiseDisjoint id := by
  intro s hs t ht ne
  obtain ⟨e,g,rfl⟩ := mem_image.mp hs
  obtain ⟨f,h,rfl⟩ := mem_image.mp ht
  refine disjoint_left.mpr fun z u v => ?_
  obtain ⟨a,m,rfl⟩ := mem_image.mp u
  obtain ⟨b,n,eq⟩ := mem_image.mp v
  have r := B.P.edge B.S i
  have same := B.tagInj x (r.inside _ h n) (r.inside _ g m) eq
  exact disjoint_left.mp (r.apart _ g _ h (fun t => ne (congrArg (B.edge x) t))) m (same ▸ n)
theorem fullGrid (x : Point) (holes : ∀ j : Fin 3, x ∈ B.gap j.castSucc) :
    Full (B.tri x) := by
  have sz (j : Fin 3) : (B.grid x j.castSucc).card = 4 := by
    have r := B.P.edge B.S j.castSucc
    rw [grid,card_image_of_injOn (fun e g f h => B.edgeInj x (r.inside e g) (r.inside f h)),
      B.lengths,ite_eq_right ((by decide : ∀ i : Fin 3, i.castSucc ≠ 3) j)]
  refine ⟨fun j => B.gridTwo x j.castSucc,fun i j ne =>
    B.gridApart x (fun eq => ne (Fin.castSucc_inj.mp eq)),sz,?_,fun i => B.gridMatching x i.castSucc,?_⟩
  · intro j
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t,m,h⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨fun eq => B.gridOff (holes j) _ m (eq ▸ h),mem_univ _⟩
    · change _ ≤ ((B.grid x j.castSucc).biUnion id).card
      rw [card_biUnion (B.gridMatching x j.castSucc)]
      simp only [id_eq]
      rw [sum_congr (s₂ := B.grid x j.castSucc) (g := fun _ => 2) rfl (B.gridTwo x j.castSucc),
        sum_const,sz]
      decide +kernel
  · intro j s hs t ht eq
    obtain ⟨e,g,rfl⟩ := mem_image.mp hs
    obtain ⟨f,h,rfl⟩ := mem_image.mp ht
    have r := B.P.edge B.S j.castSucc
    rw [B.edgeInk x (r.inside _ g) (r.size _ g),B.edgeInk x (r.inside _ h) (r.size _ h)] at eq
    exact congrArg (B.edge x) ((B.rain j.castSucc).separate g h (B.scaleInj x eq))

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

def freeAt (x : Point) (z : Shade) :=
  ∃ c : Shade, B.scale x c = z ∧ low c ∉ cols F L B.base x

theorem pointFree (hx : x ∈ outside L) : low (B.p x) ∉ cols F L B.base x := by
  intro hit
  obtain ⟨N,n,eq⟩ := mem_image.mp hit
  obtain ⟨hn,xn⟩ := mem_thru.mp n
  have ne : N ≠ L := fun i => (mem_sdiff.mp hx).2 (i ▸ xn)
  unfold base combined at eq
  split at eq
  · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
  next v =>
    have same := low_inj eq
    simp only [ne,↓reduceIte] at same
    exact mid_off B.lab (off_sub N L) (B.S.flat v hn ne)
      (mem_sdiff.mpr ⟨xn,(mem_sdiff.mp hx).2⟩) same

theorem freeZero (hx : x ∈ outside L) : B.freeAt x 0 :=
  ⟨B.p x,by simp [scale],B.pointFree hx⟩

theorem freeTag (m : M ∈ outer F L) (hx : x ∈ M) (hy : y ∈ M) (ne : x ≠ y) :
    B.freeAt x (B.tag x y) :=
  ⟨_,B.scaleBoth x y ne,B.S.missing B.lab (by simp) (by simp [ne]) m
    (by intro a t; simp only [mem_insert,mem_singleton] at t; rcases t with rfl|rfl <;> assumption)⟩

theorem usable {z : Shade} (h : B.freeAt x z) (u : z ≠ B.scale x B.u)
    (miss : z ∉ inks (B.grid x i)) : ∃ c, low c ∈ B.opts x i := by
  obtain ⟨c,rfl,good⟩ := h
  refine ⟨c,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro v
  rcases mem_union.mp v with m|m
  · obtain ⟨M,n,eq⟩ := mem_image.mp m
    obtain ⟨hm,am⟩ := mem_thru.mp n
    unfold base combined at eq
    split at eq
    · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
    have same := low_inj eq
    by_cases q : M = L
    · simp only [q,↓reduceIte] at same
      exact u (congrArg (B.scale x) same.symm)
    simp only [q,↓reduceIte] at same
    have t : M \ L ∈ B.P.R i := hitAnchor hm q (B.P.anchor i).property am
    have r := B.P.edge B.S i
    exact miss (mem_image.mpr ⟨_,mem_image_of_mem (B.edge x) t,
      (B.edgeInk x (r.inside _ t) (r.size _ t)).trans (congrArg (B.scale x) same)⟩)
  exact good m

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

structure Arm (x : Point) (M : Line) (a b : Shade) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  ab : a ≠ b
  freeA : B.freeAt x a
  freeB : B.freeAt x b
  tags : ({a,b} : Edge) = B.edge x (M.erase x)
  absent : ∀ i, ({a,b} : Edge) ∉ B.grid x i

theorem arm (m : M ∈ thru (outer F L) x) : ∃ a b, B.Arm x M a b := by
  obtain ⟨g,t⟩ := mem_thru.mp m
  have two : (M.erase x).card = 2 := by rw [card_erase_of_mem t,(mem_filter.mp g).2]
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
  obtain ⟨ax,am⟩ := mem_erase.mp (show a ∈ M.erase x by rw [eq];simp)
  obtain ⟨bx,bm⟩ := mem_erase.mp (show b ∈ M.erase x by rw [eq];simp)
  have sub := exteriorSub g
  have sep {y z : Point} (u : y ∈ M) (v : z ∈ M) (h : y ≠ z) :
      B.tag x y ≠ B.tag x z := fun e => h (B.tagInj x (sub u) (sub v) e)
  have idn : ({B.tag x a,B.tag x b} : Edge) = B.edge x (M.erase x) := by
    rw [eq,edge,image_insert,image_singleton]
  refine ⟨_,_,fun e => sep am t ax (e.trans (B.tagZero x).symm),
    fun e => sep bm t bx (e.trans (B.tagZero x).symm),sep am bm ne,
    B.freeTag g t am ax.symm,B.freeTag g t bm bx.symm,idn,?_⟩
  intro i h
  rw [idn] at h
  obtain ⟨e,k,r⟩ := mem_image.mp h
  have v := B.P.edge B.S i
  have s := erase_subset x M
  have d := B.edgeInj x (v.inside _ k) (s.trans sub) r
  rcases mem_union.mp (B.S.onRows B.P i k) with l|l
  · have u := v.size _ k
    rw [(mem_filter.mp l).2] at u
    contradiction
  exact (mem_filter.mp l).2 M g (d.symm ▸ s)

theorem disjointArm (m : M ∈ thru (outer F L) x) (n : e ∈ thru (outer F L) x)
    (ne : M ≠ e) : Disjoint (B.edge x (M.erase x)) (B.edge x (e.erase x)) := by
  obtain ⟨g,t⟩ := mem_thru.mp m
  obtain ⟨h,u⟩ := mem_thru.mp n
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨i,p,rfl⟩ := mem_image.mp a
  obtain ⟨j,q,eq⟩ := mem_image.mp b
  have v := (mem_erase.mp p).2
  have w := (mem_erase.mp q).2
  have d := B.tagInj x (exteriorSub h w) (exteriorSub g v) eq
  exact ne (B.S.g.eq (mem_filter.mp (mem_filter.mp g).1).1
    (mem_filter.mp (mem_filter.mp h).1).1 (mem_erase.mp p).1 v t (d ▸ w) u)

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

theorem lowThree (h : ∀ j : Fin 3, x ∈ B.gap j.castSucc) (d : 2 ≤ deg (outer F L) x) :
    ∃ j : Fin 3, ∃ c, low c ∈ B.opts x j.castSucc := by
  obtain ⟨M,m,N,n,ne⟩ := one_lt_card.mp (show 1 < (thru (outer F L) x).card from d)
  obtain ⟨a,b,r⟩ := B.arm m
  obtain ⟨c,d,t⟩ := B.arm n
  have sep := B.disjointArm m n ne
  rw [← r.tags,← t.tags] at sep
  have diff : ∀ i ∈ ({a,b} : Edge), ∀ j ∈ ({c,d} : Edge), i ≠ j :=
    fun _ g _ f eq => disjoint_left.mp sep g (eq.symm ▸ f)
  obtain ⟨j,z,hz,u,v⟩ := (B.fullGrid x h).free r.a0 r.b0 t.a0 t.b0 r.ab
    (diff a (by simp) c (by simp)) (diff a (by simp) d (by simp))
    (diff b (by simp) c (by simp)) (diff b (by simp) d (by simp)) t.ab
    (fun i => r.absent i.castSucc) (fun i => t.absent i.castSucc) (B.scale x B.u)
  refine ⟨j,B.usable ?_ u v⟩
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact r.freeA
  · exact r.freeB
  · exact t.freeA
  · exact t.freeB
  exact B.freeZero (mem_sdiff.mp (h 0)).1

theorem lowFour (h : ∀ i, x ∈ B.gap i) (d : 0 < deg (outer F L) x) :
    ∃ i, ∃ c, low c ∈ B.opts x i := by
  obtain ⟨M,m⟩ := card_pos.mp d
  obtain ⟨a,b,r⟩ := B.arm m
  obtain ⟨z,hz,u,v⟩ := (B.fullGrid x (fun j => h j.castSucc)).one (B.gridTwo x 3)
    (fun i => B.gridApart x ((by decide : ∀ i : Fin 3, (3 : Fin 4) ≠ i.castSucc) i))
    (B.gridOff (h 3)) r.a0 r.b0 r.ab (B.scale x B.u)
  have f : B.freeAt x z := by
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact r.freeA
    exact r.freeB
  rcases v with v|⟨j,v⟩
  · exact ⟨3,B.usable f u v⟩
  exact ⟨j.castSucc,B.usable f u v⟩

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

def bad (x : Point) := (thru (outer F L) x).image B.H
def highs (x : Point) := (univ \ B.bad x).image high
def palette := univ.image high
theorem badSize (x : Point) : (B.bad x).card = deg (outer F L) x :=
  card_image_of_injOn (fun _ m _ n => B.pin (mem_thru.mp m).1 (mem_thru.mp n).1)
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
    (cols F L B.base (B.anchor i)).card ≤ (if i = 3 then 2 else 4) + 1 := by
  have d := cols_left (F := F) B.base (B.P.anchor i).property
  rw [← B.P.size B.S, B.lengths] at d
  have b := B.bound
  unfold anchor
  split_ifs at * <;> omega

theorem listSize (hx : x ∈ outside L) (i) :
    deg (outer F L) x + (if i = (3 : Fin 4) then 2 else 0) ≤ (B.opts x i).card := by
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

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}

theorem matchOn {A : Type} [DecidableEq A] (T : Finset A) (f : A → Finset (Fin 13))
    (ok : ∀ U ⊆ T, U.card ≤ (U.biUnion f).card) :
    ∃ g : A → Fin 13, Set.InjOn g (↑T : Set A) ∧ ∀ x ∈ T, g x ∈ f x := by
  let a := fun x : ↥T => f x.val
  have hall (V : Finset ↥T) : V.card ≤ (V.biUnion a).card := by
    have d := ok (V.image Subtype.val) (by intro x m; obtain ⟨y,_,rfl⟩ := mem_image.mp m; exact y.property)
    rw [card_image_of_injective _ Subtype.val_injective] at d
    refine d.trans (card_le_card ?_)
    intro c h
    obtain ⟨x,m,n⟩ := mem_biUnion.mp h
    obtain ⟨y,v,rfl⟩ := mem_image.mp m
    exact mem_biUnion.mpr ⟨y,v,n⟩
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' a).mp hall
  refine ⟨fun x => if h : x ∈ T then g ⟨x,h⟩ else 0,?_,?_⟩
  · intro x hx y hy eq
    simp only [dite_eq_left (show x ∈ T from hx),dite_eq_left (show y ∈ T from hy)] at eq
    exact congrArg Subtype.val (inj eq)
  intro x hx
  simp only [dite_eq_left hx]
  exact hg ⟨x,hx⟩

theorem grow {A C : Finset (Fin 13)} (sub : A ⊆ C) (highs : A ⊆ Setup.palette)
    {z : Fin 13} (m : z ∈ C) (lowZ : z ∉ Setup.palette) : A.card < C.card :=
  card_lt_card ⟨sub,fun p => lowZ (highs (p m))⟩
namespace Setup
variable (B : Setup F L)

def rows (x : Point) := univ.filter (fun i => x ∈ B.gap i)
def longRows (x : Point) := (B.rows x).erase 3
def valid (x : Point) (f : Fin 4 → Fin 13) :=
  Set.InjOn f (↑(B.rows x) : Set (Fin 4)) ∧ ∀ i ∈ B.rows x, f i ∈ B.opts x i

theorem inPalette (x : Point) : B.highs x ⊆ palette :=
  image_subset_image (subset_univ _)

theorem longHall (hx : x ∈ outside L) {U : Finset (Fin 4)}
    (sub : U ⊆ B.rows x) (q : 3 ∉ U) :
    U.card ≤ (U.biUnion (B.opts x)).card := by
  rcases U.eq_empty_or_nonempty with rfl|⟨i,m⟩
  · simp
  have l (j) (n : j ∈ U) : B.opts x j ⊆ U.biUnion (B.opts x) :=
    fun _ h => mem_biUnion.mpr ⟨j,n,h⟩
  have hi := (B.highList x i).trans (l i m)
  have size := B.highsSize x
  have bd := card_le_card hi
  have count := B.listSize hx i
  have le := card_le_card (l i m)
  have ub : U ⊆ univ.erase 3 :=
    fun j n => mem_erase.mpr ⟨fun e => q (e ▸ n),mem_univ _⟩
  have three : ((univ : Finset (Fin 4)).erase 3).card = 3 := by decide
  have cap := card_le_card ub
  by_contra fail
  have eq := eq_of_subset_of_card_le ub (by omega)
  have allj (j : Fin 3) : j.castSucc ∈ U := by
    rw [eq]
    exact mem_erase.mpr ⟨(by decide : ∀ i : Fin 3, i.castSucc ≠ 3) j,mem_univ _⟩
  obtain ⟨j,c,h⟩ := B.lowThree (x := x)
    (fun j => (mem_filter.mp (sub (allj j))).2) (by omega)
  have extra := grow hi (B.inPalette x) (l _ (allj j) h) (lowOff c)
  omega

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

open scoped Classical in
noncomputable def allow (x : Point) := univ.filter (fun c => ∃ f, B.valid x f ∧ f 3 = c)
theorem highOnly {c : Fin 13} (m : c ∈ B.opts x i) (h : c ∈ palette) :
    c ∈ B.highs x := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  refine mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,?_⟩)
  intro v
  obtain ⟨M,n,rfl⟩ := mem_image.mp v
  obtain ⟨g,t⟩ := mem_thru.mp n
  exact (mem_sdiff.mp m).2 (mem_union_right _ (mem_image.mpr
    ⟨M,mem_thru.mpr ⟨out_subset_hp B.S.g (mem_filter.mp g).1,t⟩,by simp [base,combined,g]⟩))

theorem extend (hx : x ∈ outside L) (D : Finset (Fin 13)) (sub : D ⊆ B.opts x 3)
    (someD : D.Nonempty) (cover : B.opts x 3 ⊆ D ∪ B.highs x) :
    ∃ f, B.valid x f ∧ (3 ∈ B.rows x → f 3 ∈ D) := by
  let V := fun i : Fin 4 => if i = 3 then D else B.opts x i
  have same {U : Finset (Fin 4)} (q : 3 ∉ U) :
      U.biUnion (B.opts x) ⊆ U.biUnion V := by
    intro c m
    obtain ⟨i,n,g⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨i,n,by simpa only [V,ite_eq_right (show i ≠ 3 from fun e => q (e ▸ n))]⟩
  suffices ∀ U ⊆ B.rows x, U.card ≤ (U.biUnion V).card by
    obtain ⟨f,inj,v⟩ := matchOn (B.rows x) V this
    refine ⟨f,⟨inj,?_⟩,fun h => by simpa [V] using v 3 h⟩
    intro i m
    by_cases q : i = 3
    · subst i
      exact sub (by simpa [V] using v 3 m)
    simpa [V,q] using v i m
  intro U m
  by_cases q : 3 ∈ U
  case neg => exact (B.longHall hx m q).trans (card_le_card (same q))
  have ds : D ⊆ U.biUnion V := fun _ h => mem_biUnion.mpr ⟨3,q,by simpa [V] using h⟩
  by_cases small : U.card ≤ 1
  · exact small.trans (card_pos.mpr (someD.mono ds))
  obtain ⟨i,t⟩ := card_pos.mp (show 0 < (U.erase 3).card by rw [card_erase_of_mem q];omega)
  have incl (j) (n : j ∈ U) (v : j ≠ 3) : B.opts x j ⊆ U.biUnion V :=
    fun _ h => mem_biUnion.mpr ⟨j,n,by simpa [V,v] using h⟩
  have hi := (B.highList x i).trans (incl i (mem_erase.mp t).2 (mem_erase.mp t).1)
  have orig (j) (n : j ∈ U) : B.opts x j ⊆ U.biUnion V := by
    by_cases e : j = 3
    · subst j
      exact cover.trans (union_subset ds hi)
    exact incl j n e
  have le := card_le_card (orig 3 q)
  have b := B.listSize hx 3
  have ub := card_le_card hi
  have hh := B.highsSize x
  have p := card_le_univ U
  rw [Fintype.card_fin] at p
  simp only [↓reduceIte] at b
  by_contra fail
  have allU : U = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];omega)
  have any (j) : j ∈ U := by rw [allU]; simp
  obtain ⟨j,c,h⟩ := B.lowFour (x := x) (fun j => (mem_filter.mp (m (any j))).2) (by omega)
  have extra := grow hi (B.inPalette x) (orig j (any j) h) (lowOff c)
  omega

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

open scoped Classical
def regular (x : Point) := (B.longRows x).card ≤ 1

theorem feasible (hx : x ∈ outside L) : ∃ f, B.valid x f := by
  have n : (B.opts x 3).Nonempty := card_pos.mp (lt_of_lt_of_le (by simp) (B.listSize hx 3))
  obtain ⟨f,h,_⟩ := B.extend hx _ (Subset.refl _) n subset_union_left
  exact ⟨f,h⟩

theorem canLow (m : x ∈ B.gap 3) (off : low (B.p x) ∉ cols F L B.base (B.anchor 3)) :
    ∃ c ∈ B.allow x, c ∉ palette := by
  have hx := (mem_sdiff.mp m).1
  let D := B.opts x 3 \ palette
  have pos : D.Nonempty := by
    refine ⟨_,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,lowOff (B.p x)⟩⟩
    exact fun h => (mem_union.mp h).elim off (B.pointFree hx)
  have covers : B.opts x 3 ⊆ D ∪ B.highs x := by
    intro c h
    by_cases q : c ∈ palette
    · exact mem_union_right _ (B.highOnly h q)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,q⟩)
  obtain ⟨f,v,l⟩ := B.extend hx D sdiff_subset pos covers
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,f,v,rfl⟩,
    (mem_sdiff.mp (l (mem_filter.mpr ⟨mem_univ _,m⟩))).2⟩

theorem allOpts (q : 3 ∈ B.rows x) (r : B.regular x) : B.opts x 3 ⊆ B.allow x := by
  intro c m
  let V := fun i : Fin 4 => if i = 3 then ({c} : Finset (Fin 13)) else B.opts x i
  have hall (U) (s : U ⊆ B.rows x) : U.card ≤ (U.biUnion V).card := by
    by_cases q : ∃ i ∈ U, i ≠ (3 : Fin 4)
    · obtain ⟨i,n,g⟩ := q
      have sub : B.opts x i ⊆ U.biUnion V := fun _ h => mem_biUnion.mpr ⟨i,n,by simpa [V,g] using h⟩
      have u := card_le_card s
      have t := pred_card_le_card_erase (s := B.rows x) (a := 3)
      have k := B.highsSize x
      have lv := B.listSize (mem_sdiff.mp (mem_filter.mp q).2).1 i
      have hv := card_le_card (B.highList x i)
      unfold regular longRows at r
      exact le_trans (by omega) (card_le_card sub)
    push Not at q
    rcases U.eq_empty_or_nonempty with rfl|⟨i,n⟩
    · simp
    have cap : U.card ≤ 1 := card_le_one.mpr (fun _ a _ b => (q _ a).trans (q _ b).symm)
    exact cap.trans (card_pos.mpr ⟨c,mem_biUnion.mpr ⟨i,n,by simp [V,q i n]⟩⟩)
  obtain ⟨f,inj,v⟩ := matchOn (B.rows x) V hall
  refine mem_filter.mpr ⟨mem_univ _,f,⟨inj,?_⟩,by simpa [V] using v 3 q⟩
  intro i n
  by_cases e : i = 3
  · subst i
    rwa [show f 3 = c by simpa [V] using v 3 q]
  simpa [V,e] using v i n

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

theorem uniqueGap (v : i ≠ 3) (a : x ∈ B.gap i) (b : y ∈ B.gap i) : x = y :=
  card_le_one.mp (show (B.gap i).card ≤ 1 by rw [B.gapCard,ite_eq_right v]) x a y b

theorem badLine {j : Fin 4} (m : j ∈ B.bad x) :
    ∃ M ∈ outer F L, B.H M = j ∧ ∀ y, j ∈ B.bad y → y ∈ M := by
  obtain ⟨M,h,rfl⟩ := mem_image.mp m
  have g := (mem_thru.mp h).1
  refine ⟨M,g,rfl,?_⟩
  intro y u
  obtain ⟨N,n,r⟩ := mem_image.mp u
  obtain ⟨t,a⟩ := mem_thru.mp n
  exact B.pin t g r ▸ a

theorem badInter (x y : Point) (ne : x ≠ y) : (B.bad x ∩ B.bad y).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a m b n
  obtain ⟨g,h⟩ := mem_inter.mp m
  obtain ⟨j,k⟩ := mem_inter.mp n
  obtain ⟨M,t,q,w⟩ := B.badLine g
  obtain ⟨N,u,r,z⟩ := B.badLine j
  have d := B.S.g.eq (mem_filter.mp (mem_filter.mp t).1).1
    (mem_filter.mp (mem_filter.mp u).1).1 ne (w x g) (w y h) (z x j) (z y k)
  exact q.symm.trans ((congrArg B.H d).trans r)

theorem other (ne : x ≠ y) (fail : ¬B.regular x) : B.regular y := by
  have holes : (B.longRows x).card + (B.longRows y).card ≤ 3 := by
    have d : Disjoint (B.longRows x) (B.longRows y) := by
      refine disjoint_left.mpr ?_
      intro i m n
      exact ne (B.uniqueGap (mem_erase.mp m).1 (mem_filter.mp (mem_erase.mp m).2).2
        (mem_filter.mp (mem_erase.mp n).2).2)
    rw [← card_union_of_disjoint d]
    have sub : B.longRows x ∪ B.longRows y ⊆ univ.erase 3 := by
      intro i h
      rcases mem_union.mp h with m|m <;> exact mem_erase.mpr ⟨(mem_erase.mp m).1,mem_univ _⟩
    exact (card_le_card sub).trans (by decide)
  unfold regular at fail ⊢
  omega

open scoped Classical in
theorem enough (U : Finset Point) : U.card ≤ (U.filter B.regular).card + 1 := by
  have few : (U.filter (fun x => ¬ B.regular x)).card ≤ 1 :=
    card_le_one.mpr fun _ m _ n => by
      by_contra v
      exact (mem_filter.mp n).2 (B.other v (mem_filter.mp m).2)
  have eq := card_filter_add_card_filter_not (s := U) B.regular
  omega

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

open scoped Classical
theorem allHigh {T : Finset Point} (l : 4 ≤ T.card) :
    T.biUnion (fun x => univ \ B.bad x) = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra no
  have every (x) (m : x ∈ T) : i ∈ B.bad x := by
    by_contra v
    exact no (mem_biUnion.mpr ⟨x,m,mem_sdiff.mpr ⟨mem_univ _,v⟩⟩)
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨M,h,_,w⟩ := B.badLine (every x m)
  have bd := (card_le_card (show T ⊆ M from fun y n => w y (every y n))).trans (mem_filter.mp h).2.le
  omega
theorem someLow {U : Finset Point} (s : U ⊆ B.gap 3) (l : 4 ≤ U.card) :
    ∃ c ∈ U.biUnion B.allow, c ∉ palette := by
  have out (x) (m : x ∈ U) : x ∈ outside L := (mem_sdiff.mp (s m)).1
  by_cases q : ∀ x ∈ U, low (B.p x) ∈ cols F L B.base (B.anchor 3)
  · have bd : U.card ≤ (cols F L B.base (B.anchor 3)).card :=
      card_le_card_of_injOn (fun x => low (B.p x)) (fun _ m => q _ m)
        (fun _ m _ n eq => B.lab (out _ m) (out _ n) (low_inj eq))
    have cap := B.anchorBound 3
    simp only [↓reduceIte] at cap
    omega
  push Not at q
  obtain ⟨x,m,off⟩ := q
  obtain ⟨c,n,v⟩ := B.canLow (s m) off
  exact ⟨c,mem_biUnion.mpr ⟨x,m,n⟩,v⟩

theorem shortHall (U : Finset Point) (s : U ⊆ B.gap 3) :
    U.card ≤ (U.biUnion B.allow).card := by
  rcases U.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · simp
  by_cases one : U.card ≤ 1
  · obtain ⟨f,h⟩ := B.feasible (mem_sdiff.mp (s m)).1
    exact one.trans (card_pos.mpr ⟨f 3,mem_biUnion.mpr
      ⟨x,m,mem_filter.mpr ⟨mem_univ _,f,h,rfl⟩⟩⟩)
  let T := U.filter B.regular
  have enough : U.card ≤ T.card + 1 := B.enough U
  have full (y) (n : y ∈ T) : B.opts y 3 ⊆ U.biUnion B.allow := by
    obtain ⟨a,r⟩ := mem_filter.mp n
    exact fun _ h => mem_biUnion.mpr ⟨y,a,B.allOpts (mem_filter.mpr ⟨mem_univ _,s a⟩) r h⟩
  by_cases two : U.card ≤ 2
  · obtain ⟨y,n⟩ := card_pos.mp (show 0 < T.card by omega)
    have bd := B.listSize (mem_sdiff.mp (s (mem_filter.mp n).1)).1 3
    simp only [↓reduceIte] at bd
    exact le_trans (by omega) (card_le_card (full y n))
  let V := T.biUnion (fun x => univ \ B.bad x)
  have incl : V.image high ⊆ U.biUnion B.allow := by
    intro c h
    obtain ⟨i,n,rfl⟩ := mem_image.mp h
    obtain ⟨y,w,g⟩ := mem_biUnion.mp n
    exact full y w (B.highList y 3 (mem_image_of_mem _ g))
  have sz : (V.image high).card = V.card := card_image_of_injective _ high_inj
  have lo : 3 ≤ V.card := many B.bad B.badInter T (by omega)
  by_cases three : U.card ≤ 3
  · exact le_trans (by omega) (card_le_card incl)
  obtain ⟨c,n,z⟩ := B.someLow s (by omega)
  have plus := grow incl (image_subset_image (subset_univ _)) n z
  by_cases big : 4 ≤ T.card
  · have all : V = univ := B.allHigh big
    have four : V.card = 4 := by rw [all,card_univ,Fintype.card_fin]
    let A := cols F L B.base (B.anchor 3)
    let D := (U.biUnion B.allow) \ palette
    have out (y) (h : y ∈ T) := (mem_sdiff.mp (s (mem_filter.mp h).1)).1
    have lowCount : T.card ≤ (A ∪ D).card := by
      apply card_le_card_of_injOn (fun y => low (B.p y))
      · intro y h
        by_cases hit : low (B.p y) ∈ A
        · exact mem_union_left _ hit
        refine mem_union_right _ (mem_sdiff.mpr ⟨full y h ?_,lowOff _⟩)
        exact mem_sdiff.mpr ⟨mem_univ _,fun bad =>
          (mem_union.mp bad).elim hit (B.pointFree (out y h))⟩
      exact fun _ a _ b eq => B.lab (out _ a) (out _ b) (low_inj eq)
    have cap : A.card ≤ 3 := B.anchorBound 3
    have lim := card_union_le A D
    have add : D.card + palette.card = (U.biUnion B.allow).card := by
      rw [all] at incl
      exact card_sdiff_add_card_eq_card incl
    have pal : palette.card = 4 := by
      rw [palette,card_image_of_injective _ high_inj,card_univ,Fintype.card_fin]
    omega
  omega

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine.Fork.Q
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

open scoped Classical
theorem colourRows : ∃ f : Point → Fin 4 → Fin 13,
    (∀ x ∈ outside L, B.valid x (f x)) ∧
    Set.InjOn (fun x => f x 3) (↑(B.gap 3) : Set Point) := by
  obtain ⟨g,inj,hg⟩ := matchOn (B.gap 3) B.allow B.shortHall
  have pick (x) (hx : x ∈ outside L) : ∃ f, B.valid x f ∧ (x ∈ B.gap 3 → f 3 = g x) := by
    by_cases q : x ∈ B.gap 3
    · obtain ⟨f,v,e⟩ := (mem_filter.mp (hg x q)).2
      exact ⟨f,v,fun _ => e⟩
    obtain ⟨f,v⟩ := B.feasible hx
    exact ⟨f,v,fun h => (q h).elim⟩
  choose! f v e using pick
  refine ⟨f,v,?_⟩
  intro x hx y hy eq
  exact inj hx hy ((e x (mem_sdiff.mp hx).1 hx).symm.trans (eq.trans (e y (mem_sdiff.mp hy).1 hy)))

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
theorem complete : Colorable F := by
  obtain ⟨f,valid,inj⟩ := B.colourRows
  have rb (a) (ha : a ∈ L) : Rainbow B.p B.u (pairsAt F L a) := by
    simpa only [Order4.R,B.P.back a ha] using B.rain (B.P.index a)
  have proper : OutsideProper F L B.H := fun _ m _ n ne _ eq => ne (B.pin m n eq)
  refine Vacancy.finish B.S.g B.S.hl B.base
    (fun _ m _ n ne hit => B.S.combine B.lab rb proper m n ne hit)
    (fun e => f e.2 (B.P.index e.1)) ?_ ?_
  · rintro ⟨a,x⟩ m
    have g := B.cross m
    have v := (valid x (mem_sdiff.mp g).1).2 (B.P.index a) (mem_filter.mpr ⟨mem_univ _,g⟩)
    simpa only [opts,anchor,B.P.back a (mem_E.mp m).1] using v
  rintro ⟨a,x⟩ m ⟨b,y⟩ n ne hit eq
  have g := B.cross m
  have h := B.cross n
  change f x (B.P.index a) = f y (B.P.index b) at eq
  change a = b ∨ x = y at hit
  apply ne
  rcases hit with rfl|rfl
  · refine Prod.ext rfl ?_
    by_cases q : B.P.index a = 3
    · rw [q] at g h eq
      exact inj g h eq
    exact B.uniqueGap q g h
  have z := (valid x (mem_sdiff.mp g).1).1
    (show B.P.index a ∈ B.rows x from mem_filter.mpr ⟨mem_univ _,g⟩)
    (show B.P.index b ∈ B.rows x from mem_filter.mpr ⟨mem_univ _,h⟩) eq
  exact Prod.ext (B.P.unique (mem_E.mp m).1 (mem_E.mp n).1 z) rfl

end Setup
end EFL13M33Three.QuadNine.Fork.Q

namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
variable {F : Family} {L : Line}
theorem Quad.threeFull (S : Quad F L) (n : (outer F L).card ≤ 4)
    (P : Order4 F L) (rlen : ℕ) (b : rlen ≤ 2)
    (l : ∀ i, (P.R i).card = if i = 3 then rlen else 4) : Colorable F := by
  obtain ⟨B⟩ := Fork.Q.Setup.make S P rlen b l n
  exact B.complete

theorem Quad.shortFour (S : Quad F L) (n : (outer F L).card = 4)
    (P : Order4 F L) (l : SmallEnd P) : Colorable F :=
  S.threeFull n.le P 2 (by decide) l

end EFL13M33Three.QuadNine
