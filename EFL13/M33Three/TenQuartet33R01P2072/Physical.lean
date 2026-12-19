module
public import EFL13.Quick.TenPalette
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix000
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix002
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix004
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix006
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix008
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix010
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix012
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix014
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix016
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix018
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix020
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix022
public import EFL13.M33Three.TenQuartet33R01P2072.Prefix024
public import EFL13.M33Three.TenQuartet33R01P2072.Verified

@[expose] public section
namespace EFL13M33Three.TenQuartet33R01P2072
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem allprefix (i : Fin xs.size) : prefixCheck xs.size matrix i=true := by
  change Fin 25 at i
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
theorem physical : Sol 4 (insert (line 2072) (decoded [7, 193, 770, 3073, 6146])) (decoded [1092, 1156, 1284, 1540, 2116, 2180, 2308, 2564, 4108, 4116, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]) := by
  rw [← coverage,show insert (line 2072) (decoded [7, 193, 770, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  apply matrix_solve xs plans matrix valid_plans exactRows
  intro a b c d ab bc cd
  exact prefix_pass ab bc cd d.isLt (allprefix a)
end EFL13M33Three.TenQuartet33R01P2072
