module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.TenTwoGrowth.Data
public import EFL13.M33Three.TenTwoTerminal

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem okEnd4_4P18 : terminal s4_4_18 2 = true := by decide +kernel
end EFL13M33Three.TenTwoGrowth
