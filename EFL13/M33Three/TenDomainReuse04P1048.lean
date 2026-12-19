module
public import EFL13.M33Three.TenCompact03P1048
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainReuse04P1048
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem physical : Sol 4 (insert (line 1048) (decoded [7, 386, 1537, 3074, 6145])) (decoded [44, 52, 76, 84, 100, 104, 112, 140, 148, 164, 196, 268, 276, 292, 324, 524, 532, 548, 580, 644, 772, 1060, 1092, 1120, 1156, 1284, 2060, 2068, 2084, 2088, 2096, 2116, 2120, 2128, 2144, 2180, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4108, 4116, 4132, 4164, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5152, 5184, 5248, 5376]) := by
  refine TenPivot.reuse 3582863703552513 ?_ TenCompact03P1048.physical
  decide +kernel
end EFL13M33Three.TenDomainReuse04P1048
