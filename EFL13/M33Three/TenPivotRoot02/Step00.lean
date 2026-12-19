module
public import EFL13.M33Three.TenPivotRoot02.Step01

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private def w0 : Moves := [(152,3582863703552528),
(168,3582863702569488),
(176,3582863702446608),
(200,3582863671112208),
(208,3582863670989328),
(224,3582863668040208),
(1048,2682583529042448),
(1064,2682583528059408),
(1072,2682583527936528),
(1096,2682583496602128),
(1104,2682583496479248),
(1120,2682583493530128)]
private def b0 : List Nat := [44, 52, 76, 84, 100, 104, 112, 164, 196, 224, 268, 276, 292, 296, 304, 324, 328, 336, 352, 524, 532, 548, 552, 560, 580, 584, 592, 608, 644, 672, 704, 1036, 1044, 1060, 1064, 1072, 1092, 1096, 1104, 1120, 1156, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1540, 1544, 1552, 1568, 1600, 1664, 2060, 2068, 2084, 2088, 2096, 2116, 2120, 2128, 2144, 2180, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve0 (books : Books) : Sol 5 (decoded core) (decoded u0) := by
  apply table_step (p:=152) (rows:=w0) (B:=b0) (V:=u1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (152,b0) (by decide +kernel)
  · exact solve1 books
end EFL13M33Three.TenPivotRoot02
