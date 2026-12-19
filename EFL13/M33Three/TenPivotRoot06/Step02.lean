module
public import EFL13.M33Three.TenPivotRoot06.Step03

@[expose] public section
namespace EFL13M33Three.TenPivotRoot06
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u2 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 140, 148, 152, 164, 168, 176, 196, 200, 208, 224, 268, 276, 280, 292, 296, 304, 324, 328, 336, 352, 388, 392, 400, 416, 448, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w2 : Moves := [(56,3582863703552528),
(88,3582863687823888),
(104,3582863685857808),
(112,3582863685673488),
(152,3582863184507408),
(168,3582863182541328),
(176,3582863182357008),
(200,3582863135355408),
(208,3582863135171088),
(224,3582863131238928),
(280,3582851104911888),
(296,3582851102945808),
(304,3582851102761488),
(328,3582851055759888),
(336,3582851055575568),
(352,3582851051643408),
(392,3582850049126928),
(400,3582850048942608),
(416,3582850045010448),
(448,3582849966367248)]
private def b2 : List Nat := [76, 84, 100, 140, 148, 164, 196, 200, 208, 224, 268, 276, 292, 324, 328, 336, 352, 388, 392, 400, 416, 448, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve2 (books : Books) : Sol 5 (decoded core) (decoded u2) := by
  apply table_step (p:=56) (rows:=w2) (B:=b2) (V:=u3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (56,b2) (by decide +kernel)
  · exact solve3 books
end EFL13M33Three.TenPivotRoot06
