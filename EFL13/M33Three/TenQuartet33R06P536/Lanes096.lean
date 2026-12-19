module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet33R06P536.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane96 : checkedRow 112 9 matrix strips 96=true := checkedRow_of_quick (by decide +kernel)
theorem lane97 : checkedRow 112 9 matrix strips 97=true := checkedRow_of_quick (by decide +kernel)
theorem lane98 : checkedRow 112 9 matrix strips 98=true := checkedRow_of_quick (by decide +kernel)
theorem lane99 : checkedRow 112 9 matrix strips 99=true := checkedRow_of_quick (by decide +kernel)
theorem lane100 : checkedRow 112 9 matrix strips 100=true := checkedRow_of_quick (by decide +kernel)
theorem lane101 : checkedRow 112 9 matrix strips 101=true := checkedRow_of_quick (by decide +kernel)
theorem lane102 : checkedRow 112 9 matrix strips 102=true := checkedRow_of_quick (by decide +kernel)
theorem lane103 : checkedRow 112 9 matrix strips 103=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
