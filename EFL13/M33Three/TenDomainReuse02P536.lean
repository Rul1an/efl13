module
public import EFL13.M33Three.TenSplit02P152.Physical
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainReuse02P536
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem physical : Sol 4 (insert (line 536) (decoded [7, 385, 770, 3073, 6146])) (decoded [44, 52, 76, 84, 100, 104, 112, 140, 148, 164, 196, 268, 276, 292, 324, 548, 580, 608, 644, 672, 704, 1036, 1044, 1060, 1092, 1156, 1160, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1540, 1568, 1600, 1664, 2060, 2068, 2084, 2116, 2180, 2184, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2564, 2592, 2624, 2688, 4108, 4116, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4612, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]) := by
  refine TenPivot.reuse 3021975871304193 ?_ TenSplit02P152.physical
  decide +kernel
end EFL13M33Three.TenDomainReuse02P536
