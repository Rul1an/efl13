module
public import EFL13.M33Three.TenPivotRoot02.Step06

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u5 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 524, 532, 548, 580, 644, 648, 656, 672, 704, 1156, 1160, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1540, 1544, 1552, 1568, 1600, 1664, 2180, 2184, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w5 : Moves := [(524,3582863703552528),
(532,3582863703491088),
(548,3582863701525008),
(580,3582863654339088),
(4108,2682583529042448),
(4116,2682583528981008),
(4132,2682583527014928),
(4164,2682583479829008)]
private def b5 : List Nat := [52, 56, 84, 88, 100, 104, 112, 656, 672, 704, 1156, 1160, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1552, 1568, 1600, 1664, 2180, 2184, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve5 (books : Books) : Sol 5 (decoded core) (decoded u5) := by
  apply table_step (p:=524) (rows:=w5) (B:=b5) (V:=u6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (524,b5) (by decide +kernel)
  · exact solve6 books
end EFL13M33Three.TenPivotRoot02
