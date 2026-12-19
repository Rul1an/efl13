module
public import EFL13.M33Three.TenPivotRoot05.Step14

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u13 : List Nat := [1284, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w13 : Moves := [(2568,3582863703552528),
(2576,3582863703491088),
(2592,3582863701525008),
(2624,3582863654339088),
(2688,3582862647706128)]
private def b13 : List Nat := [1284, 2308, 4108, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve13 (books : Books) : Sol 5 (decoded core) (decoded u13) := by
  apply table_step (p:=2568) (rows:=w13) (B:=b13) (V:=u14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2568,b13) (by decide +kernel)
  · exact solve14 books
end EFL13M33Three.TenPivotRoot05
