module
public import EFL13.Quick.TenPalette
public import EFL13.M33Three.TenQuartet33R00P2568.Prefix000
public import EFL13.M33Three.TenQuartet33R00P2568.Prefix002
public import EFL13.M33Three.TenQuartet33R00P2568.Prefix004
public import EFL13.M33Three.TenQuartet33R00P2568.Prefix006
public import EFL13.M33Three.TenQuartet33R00P2568.Prefix008
public import EFL13.M33Three.TenQuartet33R00P2568.Prefix010
public import EFL13.M33Three.TenQuartet33R00P2568.Prefix012
public import EFL13.M33Three.TenQuartet33R00P2568.Prefix014
public import EFL13.M33Three.TenQuartet33R00P2568.Prefix016
public import EFL13.M33Three.TenQuartet33R00P2568.Verified

@[expose] public section
namespace EFL13M33Three.TenQuartet33R00P2568
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem allprefix (i : Fin xs.size) : prefixCheck xs.size matrix i=true := by
  change Fin 18 at i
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
theorem physical : Sol 4 (insert (line 2568) (decoded [7, 97, 385, 1538, 6146])) (decoded [28, 56, 88, 152, 164, 196, 280, 292, 324, 1048, 3076, 3088, 4120, 4612, 4624, 5124, 5128, 5136]) := by
  rw [← coverage,show insert (line 2568) (decoded [7, 97, 385, 1538, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  apply matrix_solve xs plans matrix valid_plans exactRows
  intro a b c d ab bc cd
  exact prefix_pass ab bc cd d.isLt (allprefix a)
end EFL13M33Three.TenQuartet33R00P2568
