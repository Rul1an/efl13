module
public import EFL13.M33Three.QuadNineTriApply
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

namespace Tri
variable {Y : Line} {T : Family} {A : Fin 4 → Family} {σ : Point ↪ Point}

theorem Edge.sendTo {e : Line} (h : Edge Y T e) (σ : Point ↪ Point) :
    Edge (Y.map σ) (send σ T) (e.map σ) := by
  refine ⟨map_subset_map.mpr h.1,by rw [card_map,h.2.1],?_⟩
  intro t m sub
  obtain ⟨v,hv,rfl⟩ := mem_image.mp m
  exact h.2.2 _ hv (map_subset_map.mp sub)

theorem Plan.pull (D : Plan (Y.map σ) (send σ T) (fun i => send σ (A i))) :
    Nonempty (Plan Y T A) := by
  let f := Equiv.ofBijective σ ⟨σ.injective,Finite.surjective_of_injective σ.injective⟩
  let g (z : Cell) : Cell := (f.symm z.1,z.2)
  have ginj : Function.Injective g := fun _ _ e =>
    Prod.ext (f.symm.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have inv (x : Point) : f.symm (σ x) = x := f.symm_apply_apply x
  refine ⟨⟨D.u,fun e => D.ink (e.map σ),fun i => (D.W i).image g,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun _ h => D.bound _ (h.sendTo σ)
  · intro e he d hd hit eq
    obtain ⟨x,hx,kx⟩ := not_disjoint_iff.mp hit
    exact map_injective σ (D.star _ (he.sendTo σ) _ (hd.sendTo σ)
      (not_disjoint_iff.mpr ⟨σ x,mem_map_of_mem σ hx,mem_map_of_mem σ kx⟩) eq)
  · intro i e he d hd eq
    exact map_injective σ (D.row i (mem_image_of_mem (fun v : Line => v.map σ) he)
      (mem_image_of_mem (fun v : Line => v.map σ) hd) eq)
  · intro i z m
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨y,free,small,row,star⟩ := D.valid i v h
    obtain ⟨x,hx,eq⟩ := mem_map.mp y
    have fst : (g v).1 = x := by change f.symm v.1 = x; rw [← eq,inv]
    rw [fst]
    refine ⟨hx,fun t => free (eq ▸ (support_send σ (A i) x).mpr t),small,?_,?_⟩
    · exact fun e m => row _ (mem_image_of_mem (fun v : Line => v.map σ) m)
    · exact fun e he m => star _ (he.sendTo σ) (mem_map.mpr ⟨x,m,eq⟩)
  · intro i z m w n eq
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,rfl⟩ := mem_image.mp n
    exact congrArg g (D.points i h t (f.symm.injective eq))
  · intro i z m w n eq
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,rfl⟩ := mem_image.mp n
    exact congrArg g (D.shades i h t eq)
  · intro i j z m n
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,eq⟩ := mem_image.mp n
    exact D.separate i j v h (ginj eq ▸ t)
  · intro i
    have lim := D.quota i
    rw [send_size] at lim
    rw [card_image_of_injective _ ginj]
    exact lim

end Tri
end EFL13M33Three.QuadNine
