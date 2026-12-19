module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet33R06P536.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane0 : checkedRow 112 9 matrix strips 0=true := checkedRow_of_quick (by decide +kernel)
theorem lane1 : checkedRow 112 9 matrix strips 1=true := checkedRow_of_quick (by decide +kernel)
theorem lane2 : checkedRow 112 9 matrix strips 2=true := checkedRow_of_quick (by decide +kernel)
theorem lane3 : checkedRow 112 9 matrix strips 3=true := checkedRow_of_quick (by decide +kernel)
theorem lane4 : checkedRow 112 9 matrix strips 4=true := checkedRow_of_quick (by decide +kernel)
theorem lane5 : checkedRow 112 9 matrix strips 5=true := checkedRow_of_quick (by decide +kernel)
theorem lane6 : checkedRow 112 9 matrix strips 6=true := checkedRow_of_quick (by decide +kernel)
theorem lane7 : checkedRow 112 9 matrix strips 7=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
