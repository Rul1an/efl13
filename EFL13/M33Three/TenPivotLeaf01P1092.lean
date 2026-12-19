module
public import EFL13.M33Three.TenPivotSmall
public import EFL13.M33Three.TrianglePacked

@[expose] public section
namespace EFL13M33Three.TenPivotLeaf01P1092
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 193, 770, 1092, 3073, 6146]
def xs : Array Nat := #[56, 2180, 2308, 2564, 4228, 4356, 4612, 5248, 5376, 5632]
def base : List Nat := [7, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 66, 72, 80, 96, 130, 132, 136, 144, 160, 193, 257, 260, 264, 272, 288, 320, 384, 513, 516, 520, 528, 544, 576, 640, 770, 1026, 1032, 1040, 1056, 1092, 1152, 1280, 1536, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3073, 4097, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6146]
def plans : List Plan := [plan base 10 2804152665442605276419782811699995474803204341159313441232895482291978772177842 604462861260,
plan base 10 3055070724593561913876921132127037767578746566790755767392309477750363864458256 904793019514,
plan base 10 6267913511343086751976661995439272487165199172437772777048702990065369097673298 875587663564,
plan base 10 2913185218764407344783913805962390814881125561714585403813787937349982661022642 951834205564]
private theorem rows : (List.range xs.size).all (smallRow xs plans)=true := by decide +kernel
theorem physical : Sol 4 (insert (line 1092) (decoded [7, 193, 770, 3073, 6146])) (decoded [56, 2180, 2308, 2564, 4228, 4356, 4612, 5248, 5376, 5632]) := by
  rw [show insert (line 1092) (decoded [7, 193, 770, 3073, 6146])=decoded core by decide +kernel]
  exact small_solve xs plans (by decide +kernel) (fun a => List.all_eq_true.mp rows _ (List.mem_range.mpr a.isLt))
theorem fails_without_plan : smallCheck xs [] 0 1 5 7=false := by decide +kernel
end EFL13M33Three.TenPivotLeaf01P1092
