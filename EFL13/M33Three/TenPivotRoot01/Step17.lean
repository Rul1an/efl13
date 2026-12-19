module
public import EFL13.M33Three.TenPivotRoot01.Step18

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u17 : List Nat := [56, 1048, 1064, 1072, 1092, 1156, 1284, 1540, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w17 : Moves := [(1048,3582863703552528),
(1064,3582863702569488),
(1072,3582863702446608)]
private def b17 : List Nat := [1092, 1156, 1284, 1540, 2060, 2068, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4108, 4116, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5152, 5184, 5248, 5376, 5632]
theorem solve17 (books : Books) : Sol 5 (decoded core) (decoded u17) := by
  apply table_step (p:=1048) (rows:=w17) (B:=b17) (V:=u18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1048,b17) (by decide +kernel)
  · exact solve18 books
end EFL13M33Three.TenPivotRoot01
