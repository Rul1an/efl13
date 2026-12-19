module
public import EFL13.M33Three.Tri344Choice
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside FourRepair Tri345
theorem pick {Q : Family} (lin : Linear Q) {T : Line} {a b c : Fin 13}
    (eq : T = {a,b,c}) (ht : T ∈ tri Q) (four : (away Q T).card = 4)
    (dc : degree Q c = 3) (six : (adj Q c).card = 6) (g : Line → Fin 13) (k : Fin 13) :
    ∃ x ∈ adj Q c, ∃ z ∈ adj Q c, ∃ i ∈ avail Q T c g k x, ∃ j ∈ avail Q T c g k z,
      i ≠ j ∧ Disjoint ({x,partner Q T g x i} : Line) ({z,partner Q T g z j} : Line) := by
  refine two_repairs _ _ _ ?_ g (partner_spec Q T g)
  intro D hD
  obtain ⟨z,hz,nz,few⟩ := sparse4 lin four six hD
  have := supply lin eq ht dc g k hz
  exact ⟨z,hz,nz,by omega⟩
end EFL13M33Three.Tri344
