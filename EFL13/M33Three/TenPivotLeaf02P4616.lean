module
public import EFL13.M33Three.TenPivotSmall
public import EFL13.M33Three.TrianglePacked

@[expose] public section
namespace EFL13M33Three.TenPivotLeaf02P4616
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 385, 770, 3073, 4616, 6146]
def xs : Array Nat := #[644, 1156, 1284, 1540, 1664, 2180, 2308, 2564, 2688, 4228, 4356, 5124, 5248, 5376]
def base : List Nat := [7, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 130, 132, 136, 144, 160, 192, 260, 264, 272, 288, 320, 385, 513, 516, 528, 544, 576, 640, 770, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3073, 4097, 4100, 4112, 4128, 4160, 4224, 4352, 4616, 5120, 6146]
def plans : List Plan := [plan base 14 3040910913979510667384633802096318054894157321701933458252964319634796771875424 17413815444282844,
plan base 14 3036510470945163407441734196807724558556072698103571947786279775409692842608320 59912211887119709,
plan base 14 2341637244679527570555717990968513065824203443713459269008114323177987728544873 21911909646653020,
plan base 14 2967297218760482096660866559569021254762814332706708585620306156072456336020588 3902498248448726]
private theorem rows : (List.range xs.size).all (smallRow xs plans)=true := by decide +kernel
theorem physical : Sol 4 (insert (line 4616) (decoded [7, 385, 770, 3073, 6146])) (decoded [644, 1156, 1284, 1540, 1664, 2180, 2308, 2564, 2688, 4228, 4356, 5124, 5248, 5376]) := by
  rw [show insert (line 4616) (decoded [7, 385, 770, 3073, 6146])=decoded core by decide +kernel]
  exact small_solve xs plans (by decide +kernel) (fun a => List.all_eq_true.mp rows _ (List.mem_range.mpr a.isLt))
theorem fails_without_plan : smallCheck xs [] 1 6 8 13=false := by decide +kernel
end EFL13M33Three.TenPivotLeaf02P4616
