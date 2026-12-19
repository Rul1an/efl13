module
public import EFL13.M33Three.TenPivotRoot05.Step16

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u15 : List Nat := [1284, 2308, 2564, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w15 : Moves := [(4360,3582863703552528),
(4368,3582863703491088),
(4384,3582863701525008),
(4416,3582863654339088),
(4480,3582862647706128)]
private def b15 : List Nat := [1284, 2308, 2564, 4612, 4624, 4640, 4672, 4736, 5124, 5136, 5152, 5184, 5248]
theorem solve15 (books : Books) : Sol 5 (decoded core) (decoded u15) := by
  apply table_step (p:=4360) (rows:=w15) (B:=b15) (V:=u16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (4360,b15) (by decide +kernel)
  · exact solve16 books
end EFL13M33Three.TenPivotRoot05
