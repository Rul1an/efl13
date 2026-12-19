module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet33R06P536.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane64 : checkedRow 112 9 matrix strips 64=true := checkedRow_of_quick (by decide +kernel)
theorem lane65 : checkedRow 112 9 matrix strips 65=true := checkedRow_of_quick (by decide +kernel)
theorem lane66 : checkedRow 112 9 matrix strips 66=true := checkedRow_of_quick (by decide +kernel)
theorem lane67 : checkedRow 112 9 matrix strips 67=true := checkedRow_of_quick (by decide +kernel)
theorem lane68 : checkedRow 112 9 matrix strips 68=true := checkedRow_of_quick (by decide +kernel)
theorem lane69 : checkedRow 112 9 matrix strips 69=true := checkedRow_of_quick (by decide +kernel)
theorem lane70 : checkedRow 112 9 matrix strips 70=true := checkedRow_of_quick (by decide +kernel)
theorem lane71 : checkedRow 112 9 matrix strips 71=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
