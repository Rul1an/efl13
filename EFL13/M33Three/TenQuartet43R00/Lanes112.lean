module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet43R00.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane112 : checkedRow 120 9 matrix strips 112=true := checkedRow_of_quick (by decide +kernel)
theorem lane113 : checkedRow 120 9 matrix strips 113=true := checkedRow_of_quick (by decide +kernel)
theorem lane114 : checkedRow 120 9 matrix strips 114=true := checkedRow_of_quick (by decide +kernel)
theorem lane115 : checkedRow 120 9 matrix strips 115=true := checkedRow_of_quick (by decide +kernel)
theorem lane116 : checkedRow 120 9 matrix strips 116=true := checkedRow_of_quick (by decide +kernel)
theorem lane117 : checkedRow 120 9 matrix strips 117=true := checkedRow_of_quick (by decide +kernel)
theorem lane118 : checkedRow 120 9 matrix strips 118=true := checkedRow_of_quick (by decide +kernel)
theorem lane119 : checkedRow 120 9 matrix strips 119=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
