module
public import EFL13.M33Three.TenPivotRoot02.Step11

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u10 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
private def w10 : Moves := [(28,3582863703552528),
(44,3582863702569488),
(52,3582863702446608),
(76,3582863671112208),
(84,3582863670989328),
(100,3582863668040208)]
private def b10 : List Nat := [100, 104, 112, 644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
theorem solve10 (books : Books) : Sol 5 (decoded core) (decoded u10) := by
  apply table_step (p:=28) (rows:=w10) (B:=b10) (V:=u11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (28,b10) (by decide +kernel)
  · exact solve11 books
end EFL13M33Three.TenPivotRoot02
