module
public import EFL13.M33Three.TenPivotSmall
public import EFL13.M33Three.TrianglePacked

@[expose] public section
namespace EFL13M33Three.TenPivotLeaf00P164
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 97, 164, 385, 1538, 6146]
def xs : Array Nat := #[28, 324, 536, 1048, 2072, 2564, 3076, 4120, 4612, 5124]
def base : List Nat := [7, 9, 10, 12, 17, 18, 20, 24, 34, 40, 48, 66, 68, 72, 80, 97, 130, 136, 144, 164, 192, 258, 260, 264, 272, 288, 320, 385, 513, 516, 520, 528, 544, 576, 640, 768, 1025, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1538, 2049, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 4097, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6146]
def plans : List Plan := [plan base 10 2246061113346725736174284903306239919117688824212005604175594571866324583593138 853818526886,
plan base 10 364405941013223731070886462249560051866616664406294922121220444909406373742402 677621648445,
plan base 10 3077548584001254007172882970347187394762191244345766505971811963091672305485920 737473846620]
private theorem rows : (List.range xs.size).all (smallRow xs plans)=true := by decide +kernel
theorem physical : Sol 4 (insert (line 164) (decoded [7, 97, 385, 1538, 6146])) (decoded [28, 324, 536, 1048, 2072, 2564, 3076, 4120, 4612, 5124]) := by
  rw [show insert (line 164) (decoded [7, 97, 385, 1538, 6146])=decoded core by decide +kernel]
  exact small_solve xs plans (by decide +kernel) (fun a => List.all_eq_true.mp rows _ (List.mem_range.mpr a.isLt))
theorem fails_without_plan : smallCheck xs [] 0 1 5 9=false := by decide +kernel
end EFL13M33Three.TenPivotLeaf00P164
