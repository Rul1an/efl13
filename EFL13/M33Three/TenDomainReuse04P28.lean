module
public import EFL13.M33Three.TenQuartet33R03P28.Physical
public import EFL13.M33Three.TenPivotReuse

@[expose] public section
namespace EFL13M33Three.TenDomainReuse04P28
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
set_option maxHeartbeats 0
theorem physical : Sol 4 (insert (line 28) (decoded [7, 386, 1537, 3074, 6145])) (decoded [100, 104, 112, 644, 772, 1156, 1284, 2180, 2308, 2564, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5248, 5376]) := by
  refine TenPivot.reuse 3582863703552513 ?_ TenQuartet33R03P28.physical
  decide +kernel
end EFL13M33Three.TenDomainReuse04P28
