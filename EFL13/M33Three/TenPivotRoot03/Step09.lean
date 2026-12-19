module
public import EFL13.M33Three.TenPivotRoot03.Step10

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u9 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 772, 1156, 1284, 2180, 2308, 2564, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5248, 5376]
private def w9 : Moves := [(28,3582863703552528),
(44,3582863702569488),
(52,3582863702446608),
(76,3582863671112208),
(84,3582863670989328),
(100,3582863668040208)]
private def b9 : List Nat := [100, 104, 112, 644, 772, 1156, 1284, 2180, 2308, 2564, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5248, 5376]
theorem solve9 (books : Books) : Sol 5 (decoded core) (decoded u9) := by
  apply table_step (p:=28) (rows:=w9) (B:=b9) (V:=u10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (28,b9) (by decide +kernel)
  · exact solve10 books
end EFL13M33Three.TenPivotRoot03
