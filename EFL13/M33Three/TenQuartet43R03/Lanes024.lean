module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet43R03.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet43R03
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane24 : checkedRow 122 8 matrix strips 24=true := checkedRow_of_quick (by decide +kernel)
theorem lane25 : checkedRow 122 8 matrix strips 25=true := checkedRow_of_quick (by decide +kernel)
theorem lane26 : checkedRow 122 8 matrix strips 26=true := checkedRow_of_quick (by decide +kernel)
theorem lane27 : checkedRow 122 8 matrix strips 27=true := checkedRow_of_quick (by decide +kernel)
theorem lane28 : checkedRow 122 8 matrix strips 28=true := checkedRow_of_quick (by decide +kernel)
theorem lane29 : checkedRow 122 8 matrix strips 29=true := checkedRow_of_quick (by decide +kernel)
theorem lane30 : checkedRow 122 8 matrix strips 30=true := checkedRow_of_quick (by decide +kernel)
theorem lane31 : checkedRow 122 8 matrix strips 31=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R03
