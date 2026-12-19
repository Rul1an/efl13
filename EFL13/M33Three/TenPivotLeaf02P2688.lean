module
public import EFL13.M33Three.TenPivotSmall
public import EFL13.M33Three.TrianglePacked

@[expose] public section
namespace EFL13M33Three.TenPivotLeaf02P2688
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 385, 770, 2688, 3073, 6146]
def xs : Array Nat := #[1156, 2308, 4612, 5376, 5632]
def base : List Nat := [7, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 130, 132, 136, 144, 160, 192, 260, 264, 272, 288, 320, 385, 513, 516, 520, 528, 544, 576, 770, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536, 2052, 2056, 2064, 2080, 2112, 2304, 2688, 3073, 4097, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6146]
def plans : List Plan := [plan base 5 1905719115964188321821888027050499629430955793540519968662154865988613332768272 890940]
private theorem rows : (List.range xs.size).all (smallRow xs plans)=true := by decide +kernel
theorem physical : Sol 4 (insert (line 2688) (decoded [7, 385, 770, 3073, 6146])) (decoded [1156, 2308, 4612, 5376, 5632]) := by
  rw [show insert (line 2688) (decoded [7, 385, 770, 3073, 6146])=decoded core by decide +kernel]
  exact small_solve xs plans (by decide +kernel) (fun a => List.all_eq_true.mp rows _ (List.mem_range.mpr a.isLt))
theorem fails_without_plan : smallCheck xs [] 0 1 2 3=false := by decide +kernel
end EFL13M33Three.TenPivotLeaf02P2688
