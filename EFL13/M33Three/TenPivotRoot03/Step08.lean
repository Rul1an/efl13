module
public import EFL13.M33Three.TenPivotRoot03.Step09

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u8 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 772, 1156, 1284, 2180, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w8 : Moves := [(2568,3582863703552528),
(2576,3582863703491088),
(2592,3582863701525008),
(2624,3582863654339088),
(5128,2722152257434128),
(5136,2722152257372688),
(5152,2722152255406608),
(5184,2722152208220688)]
private def b8 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 772, 1156, 1284, 2180, 2308, 4228, 4356, 4612, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve8 (books : Books) : Sol 5 (decoded core) (decoded u8) := by
  apply table_step (p:=2568) (rows:=w8) (B:=b8) (V:=u9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2568,b8) (by decide +kernel)
  · exact solve9 books
end EFL13M33Three.TenPivotRoot03
