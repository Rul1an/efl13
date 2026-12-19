module
public import EFL13.M33Three.TenCompact02P140
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainReuse02P524
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem physical : Sol 4 (insert (line 524) (decoded [7, 385, 770, 3073, 6146])) (decoded [52, 56, 84, 88, 100, 104, 112, 656, 672, 704, 1156, 1160, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1552, 1568, 1600, 1664, 2180, 2184, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]) := by
  refine TenPivot.reuse 3021975871304193 ?_ TenCompact02P140.physical
  decide +kernel
end EFL13M33Three.TenDomainReuse02P524
