module
public import EFL13.M33Three.TenPivotRoot05.Step15

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u14 : List Nat := [1284, 2308, 2564, 4108, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w14 : Moves := [(4108,3582863703552528),
(4116,3582863703491088),
(4132,3582863701525008),
(4164,3582863654339088),
(4228,3582862647706128)]
private def b14 : List Nat := [1284, 2308, 2564, 4368, 4384, 4416, 4480, 4624, 4640, 4672, 4736, 5136, 5152, 5184, 5248, 5376]
theorem solve14 (books : Books) : Sol 5 (decoded core) (decoded u14) := by
  apply table_step (p:=4108) (rows:=w14) (B:=b14) (V:=u15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (4108,b14) (by decide +kernel)
  · exact solve15 books
end EFL13M33Three.TenPivotRoot05
