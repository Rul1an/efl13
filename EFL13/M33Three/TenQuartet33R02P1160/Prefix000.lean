module
public import EFL13.M33Three.TenQuartet33R02P1160.Core
public import EFL13.M33Three.TenPivotPrefix

@[expose] public section
namespace EFL13M33Three.TenQuartet33R02P1160
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed TenPivot Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem prefix0 : prefixCheck xs.size matrix 0=true := by decide +kernel
theorem prefix1 : prefixCheck xs.size matrix 1=true := by decide +kernel
end EFL13M33Three.TenQuartet33R02P1160
