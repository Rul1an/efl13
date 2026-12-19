module
public import EFL13.M33Three.TenPivotRoot00.Step08

@[expose] public section
namespace EFL13M33Three.TenPivotRoot00
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u7 : List Nat := [28, 56, 88, 152, 164, 196, 280, 292, 324, 536, 1048, 2072, 2564, 2568, 2576, 3076, 3080, 3088, 4120, 4612, 4616, 4624, 5124, 5128, 5136]
private def w7 : Moves := [(2568,3582863703552528),
(2576,3582863703491088),
(3080,3581832911401488),
(3088,3581832911340048),
(4616,3318980912886288),
(4624,3318980912824848),
(5128,3317950120735248),
(5136,3317950120673808)]
private def b7 : List Nat := [28, 56, 88, 152, 164, 196, 280, 292, 324, 1048, 3076, 3088, 4120, 4612, 4624, 5124, 5128, 5136]
theorem solve7 (books : Books) : Sol 5 (decoded core) (decoded u7) := by
  apply table_step (p:=2568) (rows:=w7) (B:=b7) (V:=u8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2568,b7) (by decide +kernel)
  · exact solve8 books
end EFL13M33Three.TenPivotRoot00
