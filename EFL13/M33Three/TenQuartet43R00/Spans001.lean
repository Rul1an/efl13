module
public import EFL13.M33Three.TenQuartet43R00.Span001_002
public import EFL13.M33Three.TenQuartet43R00.Span001_014
public import EFL13.M33Three.TenQuartet43R00.Span001_026
public import EFL13.M33Three.TenQuartet43R00.Span001_038
public import EFL13.M33Three.TenQuartet43R00.Span001_050
public import EFL13.M33Three.TenQuartet43R00.Span001_062
public import EFL13.M33Three.TenQuartet43R00.Span001_074
public import EFL13.M33Three.TenQuartet43R00.Span001_086
public import EFL13.M33Three.TenQuartet43R00.Span001_098
public import EFL13.M33Three.TenQuartet43R00.Span001_110
public import EFL13.M33Three.TenQuartet43R00.Strips
public import EFL13.M33Three.QuartetLanesJoin

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem spans1 : interval 120 9 7 matrix strips 1 2 120=true := (Triangle.Packed.Lanes.join span1_2 (Triangle.Packed.Lanes.join span1_14 (Triangle.Packed.Lanes.join span1_26 (Triangle.Packed.Lanes.join span1_38 (Triangle.Packed.Lanes.join span1_50 (Triangle.Packed.Lanes.join span1_62 (Triangle.Packed.Lanes.join span1_74 (Triangle.Packed.Lanes.join span1_86 (Triangle.Packed.Lanes.join span1_98 span1_110)))))))))
end EFL13M33Three.TenQuartet43R00
