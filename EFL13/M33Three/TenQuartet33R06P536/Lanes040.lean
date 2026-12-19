module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet33R06P536.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane40 : checkedRow 112 9 matrix strips 40=true := checkedRow_of_quick (by decide +kernel)
theorem lane41 : checkedRow 112 9 matrix strips 41=true := checkedRow_of_quick (by decide +kernel)
theorem lane42 : checkedRow 112 9 matrix strips 42=true := checkedRow_of_quick (by decide +kernel)
theorem lane43 : checkedRow 112 9 matrix strips 43=true := checkedRow_of_quick (by decide +kernel)
theorem lane44 : checkedRow 112 9 matrix strips 44=true := checkedRow_of_quick (by decide +kernel)
theorem lane45 : checkedRow 112 9 matrix strips 45=true := checkedRow_of_quick (by decide +kernel)
theorem lane46 : checkedRow 112 9 matrix strips 46=true := checkedRow_of_quick (by decide +kernel)
theorem lane47 : checkedRow 112 9 matrix strips 47=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
