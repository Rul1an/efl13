module
public import EFL13.M33Three.QuadNineForkGlobal
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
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
end EFL13M33Three.QuadNine.Fork
