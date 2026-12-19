module
public import EFL13.M33Three.TenPivotRoot01.Step19

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u18 : List Nat := [56, 1092, 1156, 1284, 1540, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w18 : Moves := [(2060,3582863703552528),
(2068,3582863703491088),
(2084,3582863701525008)]
private def b18 : List Nat := [56, 1092, 1156, 1284, 1540, 2096, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve18 (books : Books) : Sol 5 (decoded core) (decoded u18) := by
  apply table_step (p:=2060) (rows:=w18) (B:=b18) (V:=u19) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2060,b18) (by decide +kernel)
  · exact solve19 books
end EFL13M33Three.TenPivotRoot01
