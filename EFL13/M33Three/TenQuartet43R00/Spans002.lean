module
public import EFL13.M33Three.TenQuartet43R00.Span002_003
public import EFL13.M33Three.TenQuartet43R00.Span002_015
public import EFL13.M33Three.TenQuartet43R00.Span002_027
public import EFL13.M33Three.TenQuartet43R00.Span002_039
public import EFL13.M33Three.TenQuartet43R00.Span002_051
public import EFL13.M33Three.TenQuartet43R00.Span002_063
public import EFL13.M33Three.TenQuartet43R00.Span002_075
public import EFL13.M33Three.TenQuartet43R00.Span002_087
public import EFL13.M33Three.TenQuartet43R00.Span002_099
public import EFL13.M33Three.TenQuartet43R00.Span002_111
public import EFL13.M33Three.TenQuartet43R00.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem spans2 : interval 120 9 7 matrix strips 2 3 120=true := (Triangle.Packed.Lanes.join span2_3 (Triangle.Packed.Lanes.join span2_15 (Triangle.Packed.Lanes.join span2_27 (Triangle.Packed.Lanes.join span2_39 (Triangle.Packed.Lanes.join span2_51 (Triangle.Packed.Lanes.join span2_63 (Triangle.Packed.Lanes.join span2_75 (Triangle.Packed.Lanes.join span2_87 (Triangle.Packed.Lanes.join span2_99 span2_111)))))))))
end EFL13M33Three.TenQuartet43R00
