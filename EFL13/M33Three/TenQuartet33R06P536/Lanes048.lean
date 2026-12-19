module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet33R06P536.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane48 : checkedRow 112 9 matrix strips 48=true := checkedRow_of_quick (by decide +kernel)
theorem lane49 : checkedRow 112 9 matrix strips 49=true := checkedRow_of_quick (by decide +kernel)
theorem lane50 : checkedRow 112 9 matrix strips 50=true := checkedRow_of_quick (by decide +kernel)
theorem lane51 : checkedRow 112 9 matrix strips 51=true := checkedRow_of_quick (by decide +kernel)
theorem lane52 : checkedRow 112 9 matrix strips 52=true := checkedRow_of_quick (by decide +kernel)
theorem lane53 : checkedRow 112 9 matrix strips 53=true := checkedRow_of_quick (by decide +kernel)
theorem lane54 : checkedRow 112 9 matrix strips 54=true := checkedRow_of_quick (by decide +kernel)
theorem lane55 : checkedRow 112 9 matrix strips 55=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
