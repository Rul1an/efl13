module
public import EFL13.M33Three.TenPivotRoot00.Step06

@[expose] public section
namespace EFL13M33Three.TenPivotRoot00
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u5 : List Nat := [28, 56, 88, 152, 164, 168, 176, 196, 200, 208, 280, 292, 296, 304, 324, 328, 336, 524, 532, 536, 1036, 1044, 1048, 2060, 2068, 2072, 2564, 2568, 2576, 3076, 3080, 3088, 4108, 4116, 4120, 4612, 4616, 4624, 5124, 5128, 5136]
private def w5 : Moves := [(168,3582863703552528),
(176,3582863703491088),
(200,3582863687823888),
(208,3582863687762448),
(296,3582859677020688),
(304,3582859676959248),
(328,3582859661292048),
(336,3582859661230608)]
private def b5 : List Nat := [28, 88, 196, 208, 280, 292, 304, 324, 328, 336, 524, 532, 536, 1036, 1044, 1048, 2060, 2068, 2072, 2564, 2568, 2576, 3076, 3080, 3088, 4108, 4116, 4120, 4612, 4616, 4624, 5124, 5128, 5136]
theorem solve5 (books : Books) : Sol 5 (decoded core) (decoded u5) := by
  apply table_step (p:=168) (rows:=w5) (B:=b5) (V:=u6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (168,b5) (by decide +kernel)
  · exact solve6 books
end EFL13M33Three.TenPivotRoot00
