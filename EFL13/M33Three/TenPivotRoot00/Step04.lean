module
public import EFL13.M33Three.TenPivotRoot00.Step05

@[expose] public section
namespace EFL13M33Three.TenPivotRoot00
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u4 : List Nat := [28, 44, 52, 56, 76, 84, 88, 140, 148, 152, 164, 168, 176, 196, 200, 208, 268, 276, 280, 292, 296, 304, 324, 328, 336, 524, 532, 536, 1036, 1044, 1048, 2060, 2068, 2072, 2564, 2568, 2576, 3076, 3080, 3088, 4108, 4116, 4120, 4612, 4616, 4624, 5124, 5128, 5136]
private def w4 : Moves := [(44,3582863703552528),
(52,3582863703491088),
(76,3582863687823888),
(84,3582863687762448),
(140,3582854612398608),
(148,3582854612337168),
(268,3582850585866768),
(276,3582850585805328)]
private def b4 : List Nat := [84, 88, 148, 152, 176, 196, 200, 208, 276, 280, 304, 324, 328, 336, 532, 536, 1044, 1048, 2068, 2072, 2564, 2568, 2576, 3076, 3080, 3088, 4116, 4120, 4612, 4616, 4624, 5124, 5128, 5136]
theorem solve4 (books : Books) : Sol 5 (decoded core) (decoded u4) := by
  apply table_step (p:=44) (rows:=w4) (B:=b4) (V:=u5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (44,b4) (by decide +kernel)
  · exact solve5 books
end EFL13M33Three.TenPivotRoot00
