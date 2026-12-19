module
public import EFL13.M33Three.TenSplit03P648.Physical
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainReuse04P648
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem physical : Sol 4 (insert (line 648) (decoded [7, 386, 1537, 3074, 6145])) (decoded [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 148, 164, 176, 196, 208, 224, 268, 276, 280, 292, 296, 304, 324, 328, 336, 352, 532, 548, 560, 580, 592, 608, 772, 784, 800, 832, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1096, 1104, 1120, 1156, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2120, 2128, 2144, 2180, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2564, 2576, 2592, 2624, 2816, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4624, 4640, 4672, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  refine TenPivot.reuse 3582863703552513 ?_ TenSplit03P648.physical
  decide +kernel
end EFL13M33Three.TenDomainReuse04P648
