module
public import EFL13.M33Three.TenSplit03P1160.Physical
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainReuse04P1160
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem physical : Sol 4 (insert (line 1160) (decoded [7, 386, 1537, 3074, 6145])) (decoded [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 148, 164, 176, 196, 208, 224, 268, 276, 280, 292, 296, 304, 324, 328, 336, 352, 524, 532, 536, 548, 552, 560, 580, 584, 592, 608, 644, 772, 1044, 1060, 1072, 1092, 1104, 1120, 1284, 1296, 1312, 1344, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2120, 2128, 2144, 2180, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5184, 5376]) := by
  refine TenPivot.reuse 3582863703552513 ?_ TenSplit03P1160.physical
  decide +kernel
end EFL13M33Three.TenDomainReuse04P1160
