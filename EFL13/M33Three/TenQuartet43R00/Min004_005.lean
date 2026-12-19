module
public import EFL13.Quick.TenBlock
public import EFL13.M33Three.TenQuartet43R00.Actions

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Triangle.Packed.Least
theorem min4_5 : segment 120 9 7 matrix strips ops 4 5 64=true := segment_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
