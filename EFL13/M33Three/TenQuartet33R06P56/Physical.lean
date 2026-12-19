module
public import EFL13.Quick.TenPalette
public import EFL13.M33Three.TenQuartet33R06P56.Prefix000
public import EFL13.M33Three.TenQuartet33R06P56.Prefix002
public import EFL13.M33Three.TenQuartet33R06P56.Prefix004
public import EFL13.M33Three.TenQuartet33R06P56.Prefix006
public import EFL13.M33Three.TenQuartet33R06P56.Prefix008
public import EFL13.M33Three.TenQuartet33R06P56.Prefix010
public import EFL13.M33Three.TenQuartet33R06P56.Prefix012
public import EFL13.M33Three.TenQuartet33R06P56.Prefix014
public import EFL13.M33Three.TenQuartet33R06P56.Prefix016
public import EFL13.M33Three.TenQuartet33R06P56.Prefix018
public import EFL13.M33Three.TenQuartet33R06P56.Prefix020
public import EFL13.M33Three.TenQuartet33R06P56.Prefix022
public import EFL13.M33Three.TenQuartet33R06P56.Prefix024
public import EFL13.M33Three.TenQuartet33R06P56.Prefix026
public import EFL13.M33Three.TenQuartet33R06P56.Prefix028
public import EFL13.M33Three.TenQuartet33R06P56.Prefix030
public import EFL13.M33Three.TenQuartet33R06P56.Prefix032
public import EFL13.M33Three.TenQuartet33R06P56.Prefix034
public import EFL13.M33Three.TenQuartet33R06P56.Verified

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P56
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem allprefix (i : Fin xs.size) : prefixCheck xs.size matrix i=true := by
  change Fin 36 at i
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
theorem physical : Sol 4 (insert (line 56) (decoded [7, 1537, 3074, 4610, 6145])) (decoded [76, 84, 100, 140, 148, 164, 196, 200, 208, 224, 268, 276, 292, 324, 328, 336, 352, 388, 392, 400, 416, 448, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← coverage,show insert (line 56) (decoded [7, 1537, 3074, 4610, 6145])=decoded core from insert_of_quick (by decide +kernel)]
  apply matrix_solve xs plans matrix valid_plans exactRows
  intro a b c d ab bc cd
  exact prefix_pass ab bc cd d.isLt (allprefix a)
end EFL13M33Three.TenQuartet33R06P56
