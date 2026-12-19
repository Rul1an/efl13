module
public import EFL13.M33Three.TenPivotRoot01.Step17

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u16 : List Nat := [56, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1540, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w16 : Moves := [(1036,3582863703552528),
(1044,3582863703491088),
(1060,3582863701525008)]
private def b16 : List Nat := [56, 1072, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve16 (books : Books) : Sol 5 (decoded core) (decoded u16) := by
  apply table_step (p:=1036) (rows:=w16) (B:=b16) (V:=u17) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1036,b16) (by decide +kernel)
  · exact solve17 books
end EFL13M33Three.TenPivotRoot01
