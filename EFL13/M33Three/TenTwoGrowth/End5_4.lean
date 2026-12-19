module
public import EFL13.M33Three.TenTwoGrowth.End5_4P0
public import EFL13.M33Three.TenTwoGrowth.End5_4P1
public import EFL13.M33Three.TenTwoGrowth.End5_4P2
public import EFL13.M33Three.TenTwoGrowth.End5_4P3
public import EFL13.M33Three.TenTwoGrowth.End5_4P4
public import EFL13.M33Three.TenTwoGrowth.End5_4P5
public import EFL13.M33Three.TenTwoGrowth.End5_4P6
public import EFL13.M33Three.TenTwoGrowth.End5_4P7
public import EFL13.M33Three.TenTwoGrowth.End5_4P8
public import EFL13.M33Three.TenTwoGrowth.End5_4P9
public import EFL13.M33Three.TenTwoGrowth.End5_4P10
public import EFL13.M33Three.TenTwoGrowth.End5_4P11

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
theorem coversEnd5_4 (s : State) (hs : s ∈ layer5_4) : terminal s 1=true := by
  simp only [layer5_4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okEnd5_4P0
  · exact okEnd5_4P1
  · exact okEnd5_4P2
  · exact okEnd5_4P3
  · exact okEnd5_4P4
  · exact okEnd5_4P5
  · exact okEnd5_4P6
  · exact okEnd5_4P7
  · exact okEnd5_4P8
  · exact okEnd5_4P9
  · exact okEnd5_4P10
  · exact okEnd5_4P11
end EFL13M33Three.TenTwoGrowth
