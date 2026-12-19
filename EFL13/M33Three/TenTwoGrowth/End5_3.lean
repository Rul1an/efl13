module
public import EFL13.M33Three.TenTwoGrowth.End5_3P0
public import EFL13.M33Three.TenTwoGrowth.End5_3P1
public import EFL13.M33Three.TenTwoGrowth.End5_3P2
public import EFL13.M33Three.TenTwoGrowth.End5_3P3
public import EFL13.M33Three.TenTwoGrowth.End5_3P4
public import EFL13.M33Three.TenTwoGrowth.End5_3P5
public import EFL13.M33Three.TenTwoGrowth.End5_3P6
public import EFL13.M33Three.TenTwoGrowth.End5_3P7
public import EFL13.M33Three.TenTwoGrowth.End5_3P8

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
theorem coversEnd5_3 (s : State) (hs : s ∈ layer5_3) : terminal s 2=true := by
  simp only [layer5_3, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okEnd5_3P0
  · exact okEnd5_3P1
  · exact okEnd5_3P2
  · exact okEnd5_3P3
  · exact okEnd5_3P4
  · exact okEnd5_3P5
  · exact okEnd5_3P6
  · exact okEnd5_3P7
  · exact okEnd5_3P8
end EFL13M33Three.TenTwoGrowth
