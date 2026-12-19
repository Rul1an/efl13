module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet43R08.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet43R08
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane120 : checkedRow 124 9 matrix strips 120=true := checkedRow_of_quick (by decide +kernel)
theorem lane121 : checkedRow 124 9 matrix strips 121=true := checkedRow_of_quick (by decide +kernel)
theorem lane122 : checkedRow 124 9 matrix strips 122=true := checkedRow_of_quick (by decide +kernel)
theorem lane123 : checkedRow 124 9 matrix strips 123=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R08
