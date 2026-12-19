module
public import EFL13.M33Three.TenQuartet43R00.Span000_001
public import EFL13.M33Three.TenQuartet43R00.Span000_013
public import EFL13.M33Three.TenQuartet43R00.Span000_025
public import EFL13.M33Three.TenQuartet43R00.Span000_037
public import EFL13.M33Three.TenQuartet43R00.Span000_049
public import EFL13.M33Three.TenQuartet43R00.Span000_061
public import EFL13.M33Three.TenQuartet43R00.Span000_073
public import EFL13.M33Three.TenQuartet43R00.Span000_085
public import EFL13.M33Three.TenQuartet43R00.Span000_097
public import EFL13.M33Three.TenQuartet43R00.Span000_109
public import EFL13.M33Three.TenQuartet43R00.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem spans0 : interval 120 9 7 matrix strips 0 1 120=true := (Triangle.Packed.Lanes.join span0_1 (Triangle.Packed.Lanes.join span0_13 (Triangle.Packed.Lanes.join span0_25 (Triangle.Packed.Lanes.join span0_37 (Triangle.Packed.Lanes.join span0_49 (Triangle.Packed.Lanes.join span0_61 (Triangle.Packed.Lanes.join span0_73 (Triangle.Packed.Lanes.join span0_85 (Triangle.Packed.Lanes.join span0_97 span0_109)))))))))
end EFL13M33Three.TenQuartet43R00
