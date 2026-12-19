module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet33R06P536.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane80 : checkedRow 112 9 matrix strips 80=true := checkedRow_of_quick (by decide +kernel)
theorem lane81 : checkedRow 112 9 matrix strips 81=true := checkedRow_of_quick (by decide +kernel)
theorem lane82 : checkedRow 112 9 matrix strips 82=true := checkedRow_of_quick (by decide +kernel)
theorem lane83 : checkedRow 112 9 matrix strips 83=true := checkedRow_of_quick (by decide +kernel)
theorem lane84 : checkedRow 112 9 matrix strips 84=true := checkedRow_of_quick (by decide +kernel)
theorem lane85 : checkedRow 112 9 matrix strips 85=true := checkedRow_of_quick (by decide +kernel)
theorem lane86 : checkedRow 112 9 matrix strips 86=true := checkedRow_of_quick (by decide +kernel)
theorem lane87 : checkedRow 112 9 matrix strips 87=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
