module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet43R00.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lane32 : checkedRow 120 9 matrix strips 32=true := checkedRow_of_quick (by decide +kernel)
theorem lane33 : checkedRow 120 9 matrix strips 33=true := checkedRow_of_quick (by decide +kernel)
theorem lane34 : checkedRow 120 9 matrix strips 34=true := checkedRow_of_quick (by decide +kernel)
theorem lane35 : checkedRow 120 9 matrix strips 35=true := checkedRow_of_quick (by decide +kernel)
theorem lane36 : checkedRow 120 9 matrix strips 36=true := checkedRow_of_quick (by decide +kernel)
theorem lane37 : checkedRow 120 9 matrix strips 37=true := checkedRow_of_quick (by decide +kernel)
theorem lane38 : checkedRow 120 9 matrix strips 38=true := checkedRow_of_quick (by decide +kernel)
theorem lane39 : checkedRow 120 9 matrix strips 39=true := checkedRow_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
