module
public import EFL13.M33Three.TenPivotRoot03.Step11

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u10 : List Nat := [56, 88, 104, 112, 644, 772, 1156, 1284, 2180, 2308, 2564, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5248, 5376]
private def w10 : Moves := [(56,3582863703552528),
(88,3582863687823888),
(104,3582863685857808),
(112,3582863685673488)]
private def b10 : List Nat := [644, 772, 1156, 1284, 2180, 2308, 2564, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5248, 5376]
theorem solve10 (books : Books) : Sol 5 (decoded core) (decoded u10) := by
  apply table_step (p:=56) (rows:=w10) (B:=b10) (V:=u11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (56,b10) (by decide +kernel)
  · exact solve11 books
end EFL13M33Three.TenPivotRoot03
