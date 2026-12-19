module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet33R06P536.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane16 : checkedRow 112 9 matrix strips 16=true := checkedRow_of_quick (by decide +kernel)
theorem lane17 : checkedRow 112 9 matrix strips 17=true := checkedRow_of_quick (by decide +kernel)
theorem lane18 : checkedRow 112 9 matrix strips 18=true := checkedRow_of_quick (by decide +kernel)
theorem lane19 : checkedRow 112 9 matrix strips 19=true := checkedRow_of_quick (by decide +kernel)
theorem lane20 : checkedRow 112 9 matrix strips 20=true := checkedRow_of_quick (by decide +kernel)
theorem lane21 : checkedRow 112 9 matrix strips 21=true := checkedRow_of_quick (by decide +kernel)
theorem lane22 : checkedRow 112 9 matrix strips 22=true := checkedRow_of_quick (by decide +kernel)
theorem lane23 : checkedRow 112 9 matrix strips 23=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
