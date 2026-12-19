module
public import EFL13.M33Three.TenTwoGrowth.End4_4P0
public import EFL13.M33Three.TenTwoGrowth.End4_4P1
public import EFL13.M33Three.TenTwoGrowth.End4_4P2
public import EFL13.M33Three.TenTwoGrowth.End4_4P3
public import EFL13.M33Three.TenTwoGrowth.End4_4P4
public import EFL13.M33Three.TenTwoGrowth.End4_4P5
public import EFL13.M33Three.TenTwoGrowth.End4_4P6
public import EFL13.M33Three.TenTwoGrowth.End4_4P7
public import EFL13.M33Three.TenTwoGrowth.End4_4P8
public import EFL13.M33Three.TenTwoGrowth.End4_4P9
public import EFL13.M33Three.TenTwoGrowth.End4_4P10
public import EFL13.M33Three.TenTwoGrowth.End4_4P11
public import EFL13.M33Three.TenTwoGrowth.End4_4P12
public import EFL13.M33Three.TenTwoGrowth.End4_4P13
public import EFL13.M33Three.TenTwoGrowth.End4_4P14
public import EFL13.M33Three.TenTwoGrowth.End4_4P15
public import EFL13.M33Three.TenTwoGrowth.End4_4P16
public import EFL13.M33Three.TenTwoGrowth.End4_4P17
public import EFL13.M33Three.TenTwoGrowth.End4_4P18
public import EFL13.M33Three.TenTwoGrowth.End4_4P19
public import EFL13.M33Three.TenTwoGrowth.End4_4P20
public import EFL13.M33Three.TenTwoGrowth.End4_4P21
public import EFL13.M33Three.TenTwoGrowth.End4_4P22

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
theorem coversEnd4_4 (s : State) (hs : s ∈ layer4_4) : terminal s 2=true := by
  simp only [layer4_4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okEnd4_4P0
  · exact okEnd4_4P1
  · exact okEnd4_4P2
  · exact okEnd4_4P3
  · exact okEnd4_4P4
  · exact okEnd4_4P5
  · exact okEnd4_4P6
  · exact okEnd4_4P7
  · exact okEnd4_4P8
  · exact okEnd4_4P9
  · exact okEnd4_4P10
  · exact okEnd4_4P11
  · exact okEnd4_4P12
  · exact okEnd4_4P13
  · exact okEnd4_4P14
  · exact okEnd4_4P15
  · exact okEnd4_4P16
  · exact okEnd4_4P17
  · exact okEnd4_4P18
  · exact okEnd4_4P19
  · exact okEnd4_4P20
  · exact okEnd4_4P21
  · exact okEnd4_4P22
end EFL13M33Three.TenTwoGrowth
