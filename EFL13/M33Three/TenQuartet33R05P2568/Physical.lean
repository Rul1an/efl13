module
public import EFL13.Quick.TenPalette
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix000
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix002
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix004
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix006
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix008
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix010
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix012
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix014
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix016
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix018
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix020
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix022
public import EFL13.M33Three.TenQuartet33R05P2568.Prefix024
public import EFL13.M33Three.TenQuartet33R05P2568.Verified

@[expose] public section
namespace EFL13M33Three.TenQuartet33R05P2568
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
theorem physical : Sol 4 (insert (line 2568) (decoded [7, 769, 1538, 3073, 6146])) (decoded [1284, 2308, 4108, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← coverage,show insert (line 2568) (decoded [7, 769, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  apply matrix_solve xs plans matrix valid_plans exactRows
  intro a b c d ab bc cd
  exact prefix_pass ab bc cd d.isLt (allprefix a)
end EFL13M33Three.TenQuartet33R05P2568
