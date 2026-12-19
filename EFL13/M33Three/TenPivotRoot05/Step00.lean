module
public import EFL13.M33Three.TenPivotRoot05.Step01

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private def w0 : Moves := [(28,3582863703552528),
(44,3582863702569488),
(52,3582863702446608),
(76,3582863671112208),
(84,3582863670989328),
(100,3582863668040208),
(140,3582862916137488),
(148,3582862916014608),
(164,3582862913065488),
(196,3582862850150928)]
private def b0 : List Nat := [100, 104, 112, 164, 168, 176, 196, 200, 208, 224, 292, 296, 304, 324, 328, 336, 352, 388, 392, 400, 416, 448, 548, 552, 560, 580, 584, 592, 608, 644, 648, 656, 672, 704, 1060, 1064, 1072, 1092, 1096, 1104, 1120, 1156, 1160, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1408, 2084, 2088, 2096, 2116, 2120, 2128, 2144, 2180, 2184, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve0 (books : Books) : Sol 5 (decoded core) (decoded u0) := by
  apply table_step (p:=28) (rows:=w0) (B:=b0) (V:=u1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (28,b0) (by decide +kernel)
  · exact solve1 books
end EFL13M33Three.TenPivotRoot05
