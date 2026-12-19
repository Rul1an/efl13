module
public import EFL13.M33Three.TenCompact03P140
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainReuse04P140
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem physical : Sol 4 (insert (line 140) (decoded [7, 386, 1537, 3074, 6145])) (decoded [52, 56, 84, 88, 100, 104, 112, 276, 292, 324, 532, 548, 580, 772, 1044, 1060, 1092, 1284, 2068, 2084, 2116, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  refine TenPivot.reuse 3582863703552513 ?_ TenCompact03P140.physical
  decide +kernel
end EFL13M33Three.TenDomainReuse04P140
