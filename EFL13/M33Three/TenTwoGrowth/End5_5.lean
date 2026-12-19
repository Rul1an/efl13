module
public import EFL13.M33Three.TenTwoGrowth.End5_5P0
public import EFL13.M33Three.TenTwoGrowth.End5_5P1
public import EFL13.M33Three.TenTwoGrowth.End5_5P2
public import EFL13.M33Three.TenTwoGrowth.End5_5P3
public import EFL13.M33Three.TenTwoGrowth.End5_5P4
public import EFL13.M33Three.TenTwoGrowth.End5_5P5
public import EFL13.M33Three.TenTwoGrowth.End5_5P6

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
theorem coversEnd5_5 (s : State) (hs : s ∈ layer5_5) : terminal s 0=true := by
  simp only [layer5_5, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okEnd5_5P0
  · exact okEnd5_5P1
  · exact okEnd5_5P2
  · exact okEnd5_5P3
  · exact okEnd5_5P4
  · exact okEnd5_5P5
  · exact okEnd5_5P6
end EFL13M33Three.TenTwoGrowth
