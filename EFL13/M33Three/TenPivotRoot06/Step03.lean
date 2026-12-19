module
public import EFL13.M33Three.TenPivotRoot06.Step04

@[expose] public section
namespace EFL13M33Three.TenPivotRoot06
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u3 : List Nat := [28, 44, 52, 76, 84, 100, 140, 148, 164, 196, 268, 276, 292, 324, 388, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w3 : Moves := [(28,3582863703552528),
(44,3582863702569488),
(52,3582863702446608),
(76,3582863671112208),
(84,3582863670989328),
(100,3582863668040208),
(140,3582862916137488),
(148,3582862916014608),
(164,3582862913065488),
(196,3582862850150928),
(268,3582846810010128),
(276,3582846809887248),
(292,3582846806938128),
(324,3582846744023568),
(388,3582845485732368)]
private def b3 : List Nat := [100, 164, 196, 292, 324, 388, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve3 (books : Books) : Sol 5 (decoded core) (decoded u3) := by
  apply table_step (p:=28) (rows:=w3) (B:=b3) (V:=u4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (28,b3) (by decide +kernel)
  · exact solve4 books
end EFL13M33Three.TenPivotRoot06
