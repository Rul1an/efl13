module
public import EFL13.M33Three.TenPivotRoot02.Step15

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u14 : List Nat := [644, 1156, 1284, 1540, 1664, 2180, 2308, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
private def w14 : Moves := [(4616,3582863703552528),
(4624,3582863703491088),
(4640,3582863701525008),
(4672,3582863654339088)]
private def b14 : List Nat := [644, 1156, 1284, 1540, 1664, 2180, 2308, 2564, 2688, 4228, 4356, 5124, 5248, 5376]
theorem solve14 (books : Books) : Sol 5 (decoded core) (decoded u14) := by
  apply table_step (p:=4616) (rows:=w14) (B:=b14) (V:=u15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (4616,b14) (by decide +kernel)
  · exact solve15 books
end EFL13M33Three.TenPivotRoot02
