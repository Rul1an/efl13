module
public import EFL13.M33Three.QuadNineMarkNormal
public import EFL13.M33Three.QuadNineThreeReserve
@[expose] public section
namespace EFL13M33Three.QuadNine.ThreeShort.Mark
open Finset LL EFL13Completion Stripe3
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open EFL13M33Three.Vacancy (outer deg)
variable {F : Family} {L : Line} {x y r : Point}

theorem chooseMark (S : Quad F L) (P : Order4 F L) (shape : Shape P)
    (hx : ∀ i, x ∈ outside L \ support (P.R i)) (hy : ∀ i : Fin 4, 1 ≤ i →
      y ∈ outside L \ support (P.R i)) (ne : x ≠ y) (U : Line) (few : U.card ≤ 4) :
    ∃ r ∈ outside L, r ≠ x ∧ r ∉ U ∧ ∃ p : Lab, ∃ u : Shade,
      Set.InjOn p (↑(outside L) : Set Point) ∧ u = middle p {x,r} ∧ u ≠ p x ∧
      Rainbow p (p x) (P.R 0) ∧ ∀ i, Rainbow p u (P.R i) := by
  obtain ⟨r,m,n,d,σ,eq,zero,one,three,f⟩ :=
    normalize (P.edge S 0) (by rw [shape];decide) S.nine (hx 0)
      (mem_sdiff.mp (hy 1 (by decide))).1 ne U few
  have good (i : Fin 4) (l : 1 ≤ i) : Short (send σ (P.R i)) := by
    refine ⟨eq ▸ (P.edge S i).sendTo σ,?_,?_,?_,?_⟩
    · rw [send_size,shape,ite_eq_left l]
    · rw [← zero,support_send]
      exact (mem_sdiff.mp (hx i)).2
    · rw [← one,support_send]
      exact (mem_sdiff.mp (hy i l)).2
    · rw [← f]
      exact send_apart σ (P.apart S (by omega))
  obtain ⟨p,u,inj,pair,neq,sp,all,h1,h2,h3⟩ := bank (good 1 (by decide))
    (good 2 (by decide)) (good 3 (by decide)) (send_apart σ (P.apart S (by decide)))
    (send_apart σ (P.apart S (by decide))) (send_apart σ (P.apart S (by decide)))
  have pull (i) (t : i ∈ outside L) : σ i ∈ firstNine := eq ▸ mem_map_of_mem σ t
  refine ⟨r,m,n,d,p ∘ σ,u,fun _ a _ b e => σ.injective (inj (pull _ a) (pull _ b) e),?_,?_,?_,?_⟩
  · rw [← middle_send,map_insert,map_singleton,zero,three,pair]
  · change u ≠ p (σ x)
    rw [zero]; exact neq
  · rw [← f,← zero] at sp
    exact sp.pull
  intro i
  rw [← f] at all
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact all.pull
  · exact h1.pull
  · exact h2.pull
  · exact h3.pull
end EFL13M33Three.QuadNine.ThreeShort.Mark
