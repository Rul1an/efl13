module
public import EFL13.M33Three.TenPivotRoot05.Step13

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u12 : List Nat := [1284, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w12 : Moves := [(2312,3582863703552528),
(2320,3582863703491088),
(2336,3582863701525008),
(2368,3582863654339088),
(2432,3582862647706128)]
private def b12 : List Nat := [1284, 2564, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve12 (books : Books) : Sol 5 (decoded core) (decoded u12) := by
  apply table_step (p:=2312) (rows:=w12) (B:=b12) (V:=u13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2312,b12) (by decide +kernel)
  · exact solve13 books
end EFL13M33Three.TenPivotRoot05
