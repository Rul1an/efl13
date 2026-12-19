module
public import EFL13.M33Three.TenPivotRoot05.Step12

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u11 : List Nat := [1284, 2060, 2068, 2084, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w11 : Moves := [(2060,3582863703552528),
(2068,3582863703491088),
(2084,3582863701525008),
(2116,3582863654339088),
(2180,3582862647706128)]
private def b11 : List Nat := [1284, 2320, 2336, 2368, 2432, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve11 (books : Books) : Sol 5 (decoded core) (decoded u11) := by
  apply table_step (p:=2060) (rows:=w11) (B:=b11) (V:=u12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2060,b11) (by decide +kernel)
  · exact solve12 books
end EFL13M33Three.TenPivotRoot05
