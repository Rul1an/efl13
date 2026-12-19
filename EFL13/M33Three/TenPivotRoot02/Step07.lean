module
public import EFL13.M33Three.TenPivotRoot02.Step08

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u7 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1160, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1540, 1544, 1552, 1568, 1600, 1664, 2180, 2184, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2564, 2568, 2576, 2592, 2624, 2688, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
private def w7 : Moves := [(1288,3582863703552528),
(1296,3582863703491088),
(1312,3582863701525008),
(1344,3582863654339088),
(2184,2682583529042448),
(2192,2682583528981008),
(2208,2682583527014928),
(2240,2682583479829008)]
private def b7 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1168, 1184, 1216, 1540, 1552, 1568, 1600, 1664, 2180, 2184, 2192, 2208, 2240, 2308, 2320, 2336, 2368, 2564, 2568, 2576, 2592, 2624, 2688, 4228, 4232, 4240, 4256, 4288, 4356, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5632]
theorem solve7 (books : Books) : Sol 5 (decoded core) (decoded u7) := by
  apply table_step (p:=1288) (rows:=w7) (B:=b7) (V:=u8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1288,b7) (by decide +kernel)
  · exact solve8 books
end EFL13M33Three.TenPivotRoot02
