module
public import EFL13.M33Three.TenPivotRoot00.Step10

@[expose] public section
namespace EFL13M33Three.TenPivotRoot00
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u9 : List Nat := [28, 164, 196, 292, 324, 536, 1048, 2072, 2564, 3076, 4120, 4612, 5124]
private def w9 : Moves := [(164,3582863703552528),
(196,3582863687823888),
(292,3582859677020688),
(324,3582859661292048)]
private def b9 : List Nat := [28, 324, 536, 1048, 2072, 2564, 3076, 4120, 4612, 5124]
theorem solve9 (books : Books) : Sol 5 (decoded core) (decoded u9) := by
  apply table_step (p:=164) (rows:=w9) (B:=b9) (V:=u10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (164,b9) (by decide +kernel)
  · exact solve10 books
end EFL13M33Three.TenPivotRoot00
