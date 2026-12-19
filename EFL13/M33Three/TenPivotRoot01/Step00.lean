module
public import EFL13.M33Three.TenPivotRoot01.Step01

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private def w0 : Moves := [(328,3582863703552528),
(336,3582863703491088),
(352,3582863701525008),
(392,3582863451894288),
(400,3582863451832848),
(416,3582863449866768),
(584,3582799279043088),
(592,3582799278981648),
(608,3582799277015568),
(648,3582799027384848),
(656,3582799027323408),
(672,3582799025357328)]
private def b0 : List Nat := [28, 44, 52, 56, 84, 100, 112, 140, 148, 152, 164, 168, 176, 276, 292, 304, 388, 400, 416, 524, 532, 536, 548, 552, 560, 580, 592, 608, 644, 648, 656, 672, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1104, 1120, 1156, 1160, 1168, 1184, 1284, 1296, 1312, 1408, 1540, 1544, 1552, 1568, 1600, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2128, 2144, 2180, 2184, 2192, 2208, 2308, 2320, 2336, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4176, 4192, 4228, 4232, 4240, 4256, 4356, 4368, 4384, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve0 (books : Books) : Sol 5 (decoded core) (decoded u0) := by
  apply table_step (p:=328) (rows:=w0) (B:=b0) (V:=u1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (328,b0) (by decide +kernel)
  · exact solve1 books
end EFL13M33Three.TenPivotRoot01
