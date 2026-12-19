module
public import EFL13.M33Three.TenPivotRoot02.Step13

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u12 : List Nat := [644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
private def w12 : Moves := [(1160,3582863703552528),
(1168,3582863703491088),
(1184,3582863701525008),
(1216,3582863654339088)]
private def b12 : List Nat := [644, 1284, 1540, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5376, 5632]
theorem solve12 (books : Books) : Sol 5 (decoded core) (decoded u12) := by
  apply table_step (p:=1160) (rows:=w12) (B:=b12) (V:=u13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1160,b12) (by decide +kernel)
  · exact solve13 books
end EFL13M33Three.TenPivotRoot02
