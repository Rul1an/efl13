module
public import EFL13.M33Three.TenPivotRoot02.Step14

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u13 : List Nat := [644, 1156, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
private def w13 : Moves := [(2312,3582863703552528),
(2320,3582863703491088),
(2336,3582863701525008),
(2368,3582863654339088)]
private def b13 : List Nat := [644, 1156, 1284, 1540, 1664, 2180, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
theorem solve13 (books : Books) : Sol 5 (decoded core) (decoded u13) := by
  apply table_step (p:=2312) (rows:=w13) (B:=b13) (V:=u14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2312,b13) (by decide +kernel)
  · exact solve14 books
end EFL13M33Three.TenPivotRoot02
