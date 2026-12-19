module
public import EFL13.M33Three.TenPivotRoot02.Step10

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u9 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2568, 2576, 2592, 2624, 2688, 4228, 4356, 4360, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
private def w9 : Moves := [(2568,3582863703552528),
(2576,3582863703491088),
(2592,3582863701525008),
(2624,3582863654339088),
(4360,2682583529042448),
(4368,2682583528981008),
(4384,2682583527014928),
(4416,2682583479829008)]
private def b9 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2320, 2336, 2368, 4228, 4356, 4360, 4368, 4384, 4416, 4612, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
theorem solve9 (books : Books) : Sol 5 (decoded core) (decoded u9) := by
  apply table_step (p:=2568) (rows:=w9) (B:=b9) (V:=u10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2568,b9) (by decide +kernel)
  · exact solve10 books
end EFL13M33Three.TenPivotRoot02
