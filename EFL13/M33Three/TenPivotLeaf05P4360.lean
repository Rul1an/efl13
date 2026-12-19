module
public import EFL13.M33Three.TenPivotSmall
public import EFL13.M33Three.TrianglePacked

@[expose] public section
namespace EFL13M33Three.TenPivotLeaf05P4360
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 769, 1538, 3073, 4360, 6146]
def xs : Array Nat := #[1284, 2308, 2564, 4612, 4624, 4640, 4672, 4736, 5124, 5136, 5152, 5184, 5248]
def base : List Nat := [7, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 258, 260, 272, 288, 320, 384, 516, 520, 528, 544, 576, 640, 769, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1538, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3073, 4097, 4100, 4112, 4128, 4160, 4224, 4360, 4608, 5120, 6146]
def plans : List Plan := [plan base 13 1905719114941960575854965543902554782222302480044360151522028655296445897982837 242568053380023,
plan base 13 21845469304107904661432374700192366308629671372009781110363243034574487730009184 3727195192873380]
private theorem rows : (List.range xs.size).all (smallRow xs plans)=true := by decide +kernel
theorem physical : Sol 4 (insert (line 4360) (decoded [7, 769, 1538, 3073, 6146])) (decoded [1284, 2308, 2564, 4612, 4624, 4640, 4672, 4736, 5124, 5136, 5152, 5184, 5248]) := by
  rw [show insert (line 4360) (decoded [7, 769, 1538, 3073, 6146])=decoded core by decide +kernel]
  exact small_solve xs plans (by decide +kernel) (fun a => List.all_eq_true.mp rows _ (List.mem_range.mpr a.isLt))
theorem fails_without_plan : smallCheck xs [] 0 2 4 10=false := by decide +kernel
end EFL13M33Three.TenPivotLeaf05P4360
