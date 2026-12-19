module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet33R06P536.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane8 : checkedRow 112 9 matrix strips 8=true := checkedRow_of_quick (by decide +kernel)
theorem lane9 : checkedRow 112 9 matrix strips 9=true := checkedRow_of_quick (by decide +kernel)
theorem lane10 : checkedRow 112 9 matrix strips 10=true := checkedRow_of_quick (by decide +kernel)
theorem lane11 : checkedRow 112 9 matrix strips 11=true := checkedRow_of_quick (by decide +kernel)
theorem lane12 : checkedRow 112 9 matrix strips 12=true := checkedRow_of_quick (by decide +kernel)
theorem lane13 : checkedRow 112 9 matrix strips 13=true := checkedRow_of_quick (by decide +kernel)
theorem lane14 : checkedRow 112 9 matrix strips 14=true := checkedRow_of_quick (by decide +kernel)
theorem lane15 : checkedRow 112 9 matrix strips 15=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
