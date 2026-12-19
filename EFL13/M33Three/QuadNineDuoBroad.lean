module
public import EFL13.M33Three.QuadNineDuoHigh
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork.R
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)
open scoped Classical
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
  have out (y) (h : y ∈ T) := (mem_sdiff.mp (s (mem_filter.mp h).1)).1
  obtain ⟨y,n⟩ := card_pos.mp (show 0 < T.card by omega)
  have bd := B.listSize (out y n) 3
  simp only [↓reduceIte] at bd
  have cap := card_le_card (full y n)
  have hi := (B.highList y 3).trans (full y n)
  have hiSize := B.highsSize y
  have hiCap := card_le_card hi
  by_cases few : U.card ≤ 3
  · omega
  have light := B.someLow s (by omega)
  by_cases four : U.card ≤ 4
  · obtain ⟨c,m,h⟩ := light
    have extra := grow hi (B.inPalette y) m h
    omega
  have inside : T ⊆ outside L := fun i m => out i m
  have big : 4 ≤ T.card := by omega
  by_cases two : B.rlen = 2
  · have limit := card_le_card s
    rw [B.gapCard,two,ite_eq_left rfl] at limit
    exact le_trans (by omega) (B.five big inside full light)
  let A := cols F L B.base (B.anchor 3)
  let D := (U.biUnion B.allow) \ palette
  have lowCount : T.card ≤ (A ∪ D).card := by
    apply card_le_card_of_injOn (fun y => low (B.p y))
    · intro z b
      by_cases hit : low (B.p z) ∈ A
      · exact mem_union_left _ hit
      refine mem_union_right _ (mem_sdiff.mpr ⟨full z b ?_,lowOff _⟩)
      exact mem_sdiff.mpr ⟨mem_univ _,fun bad =>
        (mem_union.mp bad).elim hit (B.pointFree (out z b))⟩
    exact fun _ a _ b eq => B.lab (out _ a) (out _ b) (low_inj eq)
  have acap : A.card ≤ 2 := by
    have d := cols_left (F := F) B.base (B.P.anchor 3).property
    rw [← B.P.size B.S, B.lengths,ite_eq_left rfl] at d
    have r := B.bound
    unfold A anchor
    omega
  let W := (univ.erase (3 : Fin 4)).image high
  have wh : W ⊆ U.biUnion B.allow := by
    intro c b
    obtain ⟨i,m,rfl⟩ := mem_image.mp b
    obtain ⟨z,k,h⟩ := B.avail big i (mem_erase.mp m).1
    exact full z k (B.highList z 3 (mem_image_of_mem high (mem_sdiff.mpr ⟨mem_univ _,h⟩)))
  have wc : W.card = 3 := by
    rw [show W = _ from rfl,card_image_of_injective _ high_inj]
    decide
  have dis : Disjoint D W := disjoint_left.mpr fun _ m k =>
    (mem_sdiff.mp m).2 (image_subset_image (subset_univ _) k)
  have lim := card_union_le A D
  have total := card_le_card (union_subset (show D ⊆ U.biUnion B.allow from sdiff_subset) wh)
  rw [card_union_of_disjoint dis] at total
  omega

end Setup
end EFL13M33Three.QuadNine.Fork.R

namespace EFL13M33Three.QuadNine.Fork.R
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
  have proper : OutsideProper F L B.H := B.pin.good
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
end EFL13M33Three.QuadNine.Fork.R
