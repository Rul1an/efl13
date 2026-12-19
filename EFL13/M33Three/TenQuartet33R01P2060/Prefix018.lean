module
public import EFL13.M33Three.TenQuartet33R01P2060.Core
public import EFL13.M33Three.TenPivotPrefix

@[expose] public section
namespace EFL13M33Three.TenQuartet33R01P2060
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem prefix18 : prefixCheck xs.size matrix 18=true := by decide +kernel
theorem prefix19 : prefixCheck xs.size matrix 19=true := by decide +kernel
end EFL13M33Three.TenQuartet33R01P2060
