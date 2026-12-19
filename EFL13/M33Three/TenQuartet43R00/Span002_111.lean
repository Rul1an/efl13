module
public import EFL13.M33Three.TenQuartet43R00.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem span2_111 : interval 120 9 7 matrix strips 2 111 120=true := by decide +kernel
end EFL13M33Three.TenQuartet43R00
