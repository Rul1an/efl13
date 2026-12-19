module
public import EFL13.M33Three.TenCompact05P280
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainReuse05P4120
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem physical : Sol 4 (insert (line 4120) (decoded [7, 769, 1538, 3073, 6146])) (decoded [268, 276, 292, 324, 388, 524, 532, 548, 580, 644, 1036, 1044, 1060, 1092, 1156, 1284, 1288, 1296, 1312, 1344, 1408, 2060, 2068, 2084, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4132, 4164, 4192, 4228, 4256, 4288, 4356, 4384, 4416, 4480, 4612, 4640, 4672, 4736, 5124, 5152, 5184, 5248, 5376]) := by
  refine TenPivot.reuse 2421934043443713 ?_ TenCompact05P280.physical
  decide +kernel
end EFL13M33Three.TenDomainReuse05P4120
