module
public import EFL13.M33Three.TenPivotSmall
public import EFL13.M33Three.TrianglePacked

@[expose] public section
namespace EFL13M33Three.TenPivotLeaf04P1156
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 386, 1156, 1537, 3074, 6145]
def xs : Array Nat := #[2308, 2564, 2688, 2816, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5376]
def base : List Nat := [7, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 136, 144, 160, 192, 257, 260, 264, 272, 288, 320, 386, 514, 516, 520, 528, 544, 576, 640, 768, 1032, 1040, 1056, 1088, 1156, 1280, 1537, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3074, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6145]
def plans : List Plan := [plan base 12 3178527458073757147544135838544847085700432977196017536889461817695101334361187 67988756093628,
plan base 12 3040910722183736246782643437763570187353226708285223517403802173396271086384224 58058786855644,
plan base 12 2367869644777722029205161428635003765505581558567902404481842753422491584180576 39366560646108,
plan base 12 3062622263448458150208144832561236426743292555594725825569916591097707231351904 58127447574236]
private theorem rows : (List.range xs.size).all (smallRow xs plans)=true := by decide +kernel
theorem physical : Sol 4 (insert (line 1156) (decoded [7, 386, 1537, 3074, 6145])) (decoded [2308, 2564, 2688, 2816, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5376]) := by
  rw [show insert (line 1156) (decoded [7, 386, 1537, 3074, 6145])=decoded core by decide +kernel]
  exact small_solve xs plans (by decide +kernel) (fun a => List.all_eq_true.mp rows _ (List.mem_range.mpr a.isLt))
theorem fails_without_plan : smallCheck xs [] 0 2 4 11=false := by decide +kernel
end EFL13M33Three.TenPivotLeaf04P1156
