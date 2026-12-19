module
public import EFL13.M33Three.QuadNineTwin056WayB00
public import EFL13.M33Three.QuadNineTwin056WayB03
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
theorem travel : Twin.Route shape 2 lanes := by
  apply Twin.route_ok shape_ok sizes enter
  intro r h
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,jump0⟩
  · exact ⟨_,jump1⟩
  · exact ⟨_,jump2⟩
  · exact ⟨_,jump3⟩
  · exact ⟨_,jump4⟩
  · exact ⟨_,jump5⟩
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
