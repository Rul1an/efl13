module
public import EFL13.M33Three.QuadNineTwin156WayB00
public import EFL13.M33Three.QuadNineTwin156WayB03
public import EFL13.M33Three.QuadNineTwin156WayB06
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
theorem travel : Twin.Route shape 1 lanes := by
  apply Twin.route_ok shape_ok sizes enter
  intro r h
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,jump0⟩
  · exact ⟨_,jump1⟩
  · exact ⟨_,jump2⟩
  · exact ⟨_,jump3⟩
  · exact ⟨_,jump4⟩
  · exact ⟨_,jump5⟩
  · exact ⟨_,jump6⟩
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
