module
public import EFL13.M33Three.TenPivotRoot02.Step12

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u11 : List Nat := [56, 88, 104, 112, 644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
private def w11 : Moves := [(56,3582863703552528),
(88,3582863687823888),
(104,3582863685857808),
(112,3582863685673488)]
private def b11 : List Nat := [644, 1156, 1160, 1168, 1184, 1216, 1284, 1540, 1664, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5248, 5376, 5632]
theorem solve11 (books : Books) : Sol 5 (decoded core) (decoded u11) := by
  apply table_step (p:=56) (rows:=w11) (B:=b11) (V:=u12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (56,b11) (by decide +kernel)
  · exact solve12 books
end EFL13M33Three.TenPivotRoot02
