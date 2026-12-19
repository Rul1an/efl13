module
public import EFL13.M33Three.TenPivotRoot02.Step09

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u8 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1544, 1552, 1568, 1600, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2568, 2576, 2592, 2624, 2688, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
private def w8 : Moves := [(1544,3582863703552528),
(1552,3582863703491088),
(1568,3582863701525008),
(1600,3582863654339088),
(4232,2682583529042448),
(4240,2682583528981008),
(4256,2682583527014928),
(4288,2682583479829008)]
private def b8 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1168, 1184, 1216, 1284, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2576, 2592, 2624, 2688, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4624, 4640, 4672, 4736, 5124, 5248, 5376]
theorem solve8 (books : Books) : Sol 5 (decoded core) (decoded u8) := by
  apply table_step (p:=1544) (rows:=w8) (B:=b8) (V:=u9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1544,b8) (by decide +kernel)
  · exact solve9 books
end EFL13M33Three.TenPivotRoot02
