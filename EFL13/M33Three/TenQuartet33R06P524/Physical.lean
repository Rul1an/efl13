module
public import EFL13.Quick.TenPalette
public import EFL13.M33Three.TenQuartet33R06P524.Prefix000
public import EFL13.M33Three.TenQuartet33R06P524.Prefix002
public import EFL13.M33Three.TenQuartet33R06P524.Prefix004
public import EFL13.M33Three.TenQuartet33R06P524.Prefix006
public import EFL13.M33Three.TenQuartet33R06P524.Prefix008
public import EFL13.M33Three.TenQuartet33R06P524.Prefix010
public import EFL13.M33Three.TenQuartet33R06P524.Prefix012
public import EFL13.M33Three.TenQuartet33R06P524.Prefix014
public import EFL13.M33Three.TenQuartet33R06P524.Prefix016
public import EFL13.M33Three.TenQuartet33R06P524.Prefix018
public import EFL13.M33Three.TenQuartet33R06P524.Prefix020
public import EFL13.M33Three.TenQuartet33R06P524.Prefix022
public import EFL13.M33Three.TenQuartet33R06P524.Prefix024
public import EFL13.M33Three.TenQuartet33R06P524.Prefix026
public import EFL13.M33Three.TenQuartet33R06P524.Prefix028
public import EFL13.M33Three.TenQuartet33R06P524.Prefix030
public import EFL13.M33Three.TenQuartet33R06P524.Prefix032
public import EFL13.M33Three.TenQuartet33R06P524.Prefix034
public import EFL13.M33Three.TenQuartet33R06P524.Prefix036
public import EFL13.M33Three.TenQuartet33R06P524.Prefix038
public import EFL13.M33Three.TenQuartet33R06P524.Prefix040
public import EFL13.M33Three.TenQuartet33R06P524.Prefix042
public import EFL13.M33Three.TenQuartet33R06P524.Prefix044
public import EFL13.M33Three.TenQuartet33R06P524.Prefix046
public import EFL13.M33Three.TenQuartet33R06P524.Prefix048
public import EFL13.M33Three.TenQuartet33R06P524.Prefix050
public import EFL13.M33Three.TenQuartet33R06P524.Prefix052
public import EFL13.M33Three.TenQuartet33R06P524.Prefix054
public import EFL13.M33Three.TenQuartet33R06P524.Prefix056
public import EFL13.M33Three.TenQuartet33R06P524.Verified

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P524
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem allprefix (i : Fin xs.size) : prefixCheck xs.size matrix i=true := by
  change Fin 57 at i
  fin_cases i
  · exact prefix0
  · exact prefix1
  · exact prefix2
  · exact prefix3
  · exact prefix4
  · exact prefix5
  · exact prefix6
  · exact prefix7
  · exact prefix8
  · exact prefix9
  · exact prefix10
  · exact prefix11
  · exact prefix12
  · exact prefix13
  · exact prefix14
  · exact prefix15
  · exact prefix16
  · exact prefix17
  · exact prefix18
  · exact prefix19
  · exact prefix20
  · exact prefix21
  · exact prefix22
  · exact prefix23
  · exact prefix24
  · exact prefix25
  · exact prefix26
  · exact prefix27
  · exact prefix28
  · exact prefix29
  · exact prefix30
  · exact prefix31
  · exact prefix32
  · exact prefix33
  · exact prefix34
  · exact prefix35
  · exact prefix36
  · exact prefix37
  · exact prefix38
  · exact prefix39
  · exact prefix40
  · exact prefix41
  · exact prefix42
  · exact prefix43
  · exact prefix44
  · exact prefix45
  · exact prefix46
  · exact prefix47
  · exact prefix48
  · exact prefix49
  · exact prefix50
  · exact prefix51
  · exact prefix52
  · exact prefix53
  · exact prefix54
  · exact prefix55
  · exact prefix56
theorem physical : Sol 4 (insert (line 524) (decoded [7, 1537, 3074, 4610, 6145])) (decoded [52, 56, 84, 88, 100, 104, 112, 148, 152, 164, 168, 176, 196, 200, 208, 224, 276, 280, 292, 296, 304, 324, 328, 336, 352, 388, 392, 400, 416, 448, 1044, 1060, 1092, 1156, 1284, 2068, 2084, 2116, 2180, 2308, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4228, 4356, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← coverage,show insert (line 524) (decoded [7, 1537, 3074, 4610, 6145])=decoded core from insert_of_quick (by decide +kernel)]
  apply matrix_solve xs plans matrix valid_plans exactRows
  intro a b c d ab bc cd
  exact prefix_pass ab bc cd d.isLt (allprefix a)
end EFL13M33Three.TenQuartet33R06P524
