module
public import EFL13.M33Three.TenPivotRoot06.Step05

@[expose] public section
namespace EFL13M33Three.TenPivotRoot06
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u4 : List Nat := [2564, 2568, 2576, 2592, 2624, 2688, 2816, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w4 : Moves := [(2568,3582863703552528),
(2576,3582863703491088),
(2592,3582863701525008),
(2624,3582863654339088),
(2688,3582862647706128),
(2816,3582842515046928),
(5128,3317950120735248),
(5136,3317950120673808),
(5152,3317950118707728),
(5184,3317950071521808),
(5248,3317949064888848),
(5376,3317928932229648)]
private def b4 : List Nat := [5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve4 (books : Books) : Sol 5 (decoded core) (decoded u4) := by
  apply table_step (p:=2568) (rows:=w4) (B:=b4) (V:=u5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=6) (b:=2568) (xs:=b4) (by decide +kernel) D n sub lin).elim
  · exact solve5 books
end EFL13M33Three.TenPivotRoot06
