module
public import EFL13.M33Three.QuadNineRowCodes
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace Bits
theorem split (qs : List Four) (n : ℕ) (u : Each (qs.take n)) (v : Each (qs.drop n)) :
    Each qs := by
  have t := append u v
  rwa [List.take_append_drop] at t

theorem chain {qs : List Four} {qss : List (List Four)}
    (a : Each qs) (b : Each qss.flatten) : Each (qs :: qss).flatten := by
  rw [List.flatten_cons]
  exact append a b

theorem empty : Each ([] : List Four) := by
  intro q h
  simp at h
end Bits
end EFL13M33Three.QuadNine.NineRows
