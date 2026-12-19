module
public import EFL13.M33Three.TenCompact03P524
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainReuse04P524
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem physical : Sol 4 (insert (line 524) (decoded [7, 386, 1537, 3074, 6145])) (decoded [52, 56, 84, 88, 100, 104, 112, 1044, 1060, 1092, 1156, 1284, 2068, 2084, 2116, 2180, 2308, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4228, 4356, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  refine TenPivot.reuse 3582863703552513 ?_ TenCompact03P524.physical
  decide +kernel
end EFL13M33Three.TenDomainReuse04P524
