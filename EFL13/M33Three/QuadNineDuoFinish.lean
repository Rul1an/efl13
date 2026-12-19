module
public import EFL13.M33Three.QuadNineDuoLocal
@[expose] public section
namespace EFL13M33Three.QuadNine.Duo
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)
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
  obtain ⟨f,ok,left,right⟩ := B.solved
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

theorem fourPaint (n : (outer F L).card ≤ 4) : ∃ H, OutsideProper F L H := by
  classical
  let g := Fintype.equivFin (↥(outer F L))
  have cap : Fintype.card ↥(outer F L) ≤ 4 := by rwa [Fintype.card_coe]
  let H (e : Line) : Fin 4 := if h : e ∈ outer F L then Fin.castLE cap (g ⟨e,h⟩) else 3
  refine ⟨H,?_⟩
  intro e m f h ne _ eq
  apply ne
  simp only [H,dite_eq_left m,dite_eq_left h] at eq
  have t : g ⟨e,m⟩ = g ⟨f,h⟩ := Fin.ext (congrArg (fun j : Fin 4 => j.val) eq)
  exact congrArg Subtype.val (g.injective t)

theorem evenWithPalette (S : Quad F L) (P : Order4 F L) (l : EvenEnd P)
    (H : Line → Fin 4) (good : OutsideProper F L H) : Colorable F := by
  obtain ⟨B⟩ := Setup.make S P l H good
  exact B.complete

theorem even (S : Quad F L) (n : (outer F L).card ≤ 4)
    (P : Order4 F L) (l : EvenEnd P) : Colorable F := by
  obtain ⟨H,w⟩ := fourPaint n
  exact evenWithPalette S P l H w

end EFL13M33Three.QuadNine.Duo
