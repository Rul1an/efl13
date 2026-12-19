module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet33R06P536.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane56 : checkedRow 112 9 matrix strips 56=true := checkedRow_of_quick (by decide +kernel)
theorem lane57 : checkedRow 112 9 matrix strips 57=true := checkedRow_of_quick (by decide +kernel)
theorem lane58 : checkedRow 112 9 matrix strips 58=true := checkedRow_of_quick (by decide +kernel)
theorem lane59 : checkedRow 112 9 matrix strips 59=true := checkedRow_of_quick (by decide +kernel)
theorem lane60 : checkedRow 112 9 matrix strips 60=true := checkedRow_of_quick (by decide +kernel)
theorem lane61 : checkedRow 112 9 matrix strips 61=true := checkedRow_of_quick (by decide +kernel)
theorem lane62 : checkedRow 112 9 matrix strips 62=true := checkedRow_of_quick (by decide +kernel)
theorem lane63 : checkedRow 112 9 matrix strips 63=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
