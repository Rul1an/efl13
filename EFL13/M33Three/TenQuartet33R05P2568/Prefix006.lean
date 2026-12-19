module
public import EFL13.M33Three.TenQuartet33R05P2568.Core
public import EFL13.M33Three.TenPivotPrefix

@[expose] public section
namespace EFL13M33Three.TenQuartet33R05P2568
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem prefix6 : prefixCheck xs.size matrix 6=true := by decide +kernel
theorem prefix7 : prefixCheck xs.size matrix 7=true := by decide +kernel
end EFL13M33Three.TenQuartet33R05P2568
