module
public import EFL13.M33Three.TenSplit01P76.Physical
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainReuse01P268
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem physical : Sol 4 (insert (line 268) (decoded [7, 193, 770, 3073, 6146])) (decoded [52, 56, 304, 532, 536, 548, 552, 560, 580, 644, 1044, 1048, 1060, 1064, 1072, 1092, 1096, 1104, 1120, 1156, 1160, 1168, 1184, 1296, 1312, 1344, 1408, 1540, 1544, 1552, 1568, 1600, 1664, 2068, 2072, 2084, 2088, 2096, 2116, 2120, 2128, 2144, 2180, 2184, 2192, 2208, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4116, 4120, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4232, 4240, 4256, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]) := by
  refine TenPivot.reuse 3021967314924033 ?_ TenSplit01P76.physical
  decide +kernel
end EFL13M33Three.TenDomainReuse01P268
