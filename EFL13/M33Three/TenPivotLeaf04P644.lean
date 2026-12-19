module
public import EFL13.M33Three.TenPivotSmall
public import EFL13.M33Three.TrianglePacked

@[expose] public section
namespace EFL13M33Three.TenPivotLeaf04P644
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 386, 644, 1537, 3074, 6145]
def xs : Array Nat := #[1284, 2308, 2816, 4356, 4616, 4624, 4640, 4672, 4864, 5124, 5248, 5376]
def base : List Nat := [7, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 136, 144, 160, 192, 257, 260, 264, 272, 288, 320, 386, 514, 520, 528, 544, 576, 644, 768, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1537, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3074, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6145]
def plans : List Plan := [plan base 12 1167649617571663880755722751277779515174713306545185071298128789484662417999217 220644764334540,
plan base 12 2396817225374863642326759685796376411901205648291651231107402321001409796314220 35516927587802]
private theorem rows : (List.range xs.size).all (smallRow xs plans)=true := by decide +kernel
theorem physical : Sol 4 (insert (line 644) (decoded [7, 386, 1537, 3074, 6145])) (decoded [1284, 2308, 2816, 4356, 4616, 4624, 4640, 4672, 4864, 5124, 5248, 5376]) := by
  rw [show insert (line 644) (decoded [7, 386, 1537, 3074, 6145])=decoded core by decide +kernel]
  exact small_solve xs plans (by decide +kernel) (fun a => List.all_eq_true.mp rows _ (List.mem_range.mpr a.isLt))
theorem fails_without_plan : smallCheck xs [] 0 2 4 10=false := by decide +kernel
end EFL13M33Three.TenPivotLeaf04P644
