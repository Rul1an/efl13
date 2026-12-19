module
public import EFL13.M33Three.TenQuartet33R06P56.Book

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P56
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column4 : cols[4]! = planes plans 4 := by decide +kernel
theorem column5 : cols[5]! = planes plans 5 := by decide +kernel
theorem column6 : cols[6]! = planes plans 6 := by decide +kernel
theorem column7 : cols[7]! = planes plans 7 := by decide +kernel
end EFL13M33Three.TenQuartet33R06P56
