module
public import EFL13.M33Three.TenPivotRoot03.Step06

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u5 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 140, 148, 164, 196, 268, 276, 292, 324, 524, 532, 548, 580, 644, 772, 1036, 1044, 1060, 1092, 1156, 1284, 2060, 2068, 2084, 2116, 2180, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4108, 4116, 4132, 4164, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w5 : Moves := [(140,3582863703552528),
(148,3582863703491088),
(164,3582863701525008),
(196,3582863654339088),
(268,3582859677020688),
(276,3582859676959248),
(292,3582859674993168),
(324,3582859627807248)]
private def b5 : List Nat := [52, 56, 84, 88, 100, 104, 112, 276, 292, 324, 532, 548, 580, 772, 1044, 1060, 1092, 1284, 2068, 2084, 2116, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve5 (books : Books) : Sol 5 (decoded core) (decoded u5) := by
  apply table_step (p:=140) (rows:=w5) (B:=b5) (V:=u6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (140,b5) (by decide +kernel)
  · exact solve6 books
end EFL13M33Three.TenPivotRoot03
