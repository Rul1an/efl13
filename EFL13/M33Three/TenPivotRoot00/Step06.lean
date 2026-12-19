module
public import EFL13.M33Three.TenPivotRoot00.Step07

@[expose] public section
namespace EFL13M33Three.TenPivotRoot00
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u6 : List Nat := [28, 56, 88, 152, 164, 196, 280, 292, 324, 524, 532, 536, 1036, 1044, 1048, 2060, 2068, 2072, 2564, 2568, 2576, 3076, 3080, 3088, 4108, 4116, 4120, 4612, 4616, 4624, 5124, 5128, 5136]
private def w6 : Moves := [(524,3582863703552528),
(532,3582863703491088),
(1036,3581832911401488),
(1044,3581832911340048),
(2060,2987065840251408),
(2068,2987065840189968),
(4108,2723183049585168),
(4116,2723183049523728)]
private def b6 : List Nat := [56, 88, 152, 164, 196, 280, 292, 324, 1044, 1048, 2068, 2072, 2576, 3076, 3080, 3088, 4116, 4120, 4624, 5124, 5128, 5136]
theorem solve6 (books : Books) : Sol 5 (decoded core) (decoded u6) := by
  apply table_step (p:=524) (rows:=w6) (B:=b6) (V:=u7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (524,b6) (by decide +kernel)
  · exact solve7 books
end EFL13M33Three.TenPivotRoot00
