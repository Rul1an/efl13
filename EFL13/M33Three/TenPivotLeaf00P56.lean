module
public import EFL13.M33Three.TenPivotSmall
public import EFL13.M33Three.TrianglePacked

@[expose] public section
namespace EFL13M33Three.TenPivotLeaf00P56
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 56, 97, 385, 1538, 6146]
def xs : Array Nat := #[164, 196, 292, 324, 2564, 3076, 4612, 5124]
def base : List Nat := [7, 9, 10, 12, 17, 18, 20, 34, 36, 56, 66, 68, 72, 80, 97, 130, 132, 136, 144, 160, 192, 258, 260, 264, 272, 288, 320, 385, 513, 516, 520, 528, 544, 576, 640, 768, 1025, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1538, 2049, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 4097, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6146]
def plans : List Plan := [plan base 8 3731253703833803292933061437472692405818711186595404693228662573506754641107040 2071213010,
plan base 8 2728476132323136265498613125021540418257130290543706564284398610524241705736288 1532810157]
private theorem rows : (List.range xs.size).all (smallRow xs plans)=true := by decide +kernel
theorem physical : Sol 4 (insert (line 56) (decoded [7, 97, 385, 1538, 6146])) (decoded [164, 196, 292, 324, 2564, 3076, 4612, 5124]) := by
  rw [show insert (line 56) (decoded [7, 97, 385, 1538, 6146])=decoded core by decide +kernel]
  exact small_solve xs plans (by decide +kernel) (fun a => List.all_eq_true.mp rows _ (List.mem_range.mpr a.isLt))
theorem fails_without_plan : smallCheck xs [] 0 3 4 7=false := by decide +kernel
end EFL13M33Three.TenPivotLeaf00P56
