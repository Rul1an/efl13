module
public import EFL13.M33Three.QuadNineMove
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter EFL13Completion
open EFL13Geometry (Family)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2600000
variable {Y : Line} {A B : Family} {σ : P ↪ P} {p : Lab} {u : Shade}

theorem Extra.pull (h : Extra (Y.map σ) p u (send σ A) (send σ B)) :
    Extra Y (p ∘ σ) u A B := by
  constructor
  · intro a b
    have d := h.singles ((send_size σ A).trans a) ((send_size σ B).trans b)
    rw [free_send,free_send,← map_union,card_map] at d
    exact d
  · intro a b
    have d := h.doubles ((send_size σ A).trans a) ((send_size σ B).trans b)
    rw [free_send,free_send,← map_union,card_map,card_map,card_map] at d
    exact d

def RootBank (t : PairState) : Prop :=
  ∀ A B C D : Family, A.image mask = t.1.toFinset → B.image mask = t.2.toFinset →
    Row firstNine C → Row firstNine D → C.card = D.card →
    (C.card = 1 ∨ C.card = 2 ∨ C.card = 4) → Disjoint C D →
    ∃ p u, Set.InjOn p (↑firstNine : Set Point) ∧ Rainbow p u A ∧ Rainbow p u B ∧
      Rainbow p u C ∧ Rainbow p u D ∧ Extra firstNine p u C D

theorem bankOfFive (size : Y.card = 9) (roots : ∀ t ∈ duo8, RootBank t) : Bank Y := by
  intro A B C D a b sa sb off c d eq which dis
  obtain ⟨t,mt,σ,base,x,y⟩ := normalPair size a b sa sb off
  have move {R : Family} {r : Rep} (h : reprOf R σ r) : (send σ R).image mask = r.toFinset := by
    rw [send,image_image];exact h
  obtain ⟨p,u,lab,ra,rb,rc,rd,extra⟩ := roots t mt (send σ A) (send σ B) (send σ C) (send σ D)
    (move x) (move y) (base ▸ c.sendTo σ) (base ▸ d.sendTo σ)
    (by rw [send_size,send_size,eq]) (by rw [send_size];exact which) (send_apart σ dis)
  refine ⟨p ∘ σ,u,?_,ra.pull,rb.pull,rc.pull,rd.pull,?_⟩
  · rw [← base] at lab
    intro i hi j hj h
    exact σ.injective (lab (mem_map_of_mem σ hi) (mem_map_of_mem σ hj) h)
  · rw [← base] at extra
    exact extra.pull

theorem Quad.viaFive {F : Family} {L : Line} (S : Quad F L) (zero : (outer F L).card = 0)
    (roots : ∀ t ∈ duo8, RootBank t) : Colorable F :=
  S.viaBank zero (bankOfFive S.nine roots)
end EFL13M33Three.QuadNine
