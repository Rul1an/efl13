module
public import EFL13.M33Three.TenPivotRoot00.Step09

@[expose] public section
namespace EFL13M33Three.TenPivotRoot00
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u8 : List Nat := [28, 56, 88, 152, 164, 196, 280, 292, 324, 536, 1048, 2072, 2564, 3076, 4120, 4612, 5124]
private def w8 : Moves := [(56,3582863703552528),
(88,3582863687823888),
(152,3582854612398608),
(280,3582850585866768)]
private def b8 : List Nat := [164, 196, 292, 324, 2564, 3076, 4612, 5124]
theorem solve8 (books : Books) : Sol 5 (decoded core) (decoded u8) := by
  apply table_step (p:=56) (rows:=w8) (B:=b8) (V:=u9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (56,b8) (by decide +kernel)
  · exact solve9 books
end EFL13M33Three.TenPivotRoot00
