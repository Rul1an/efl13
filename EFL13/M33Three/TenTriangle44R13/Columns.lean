module
public import EFL13.M33Three.TenTriangle44R13.InkColumns
public import EFL13.M33Three.TriangleStream

@[expose] public section
namespace EFL13M33Three.TenTriangle44R13
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem exactCols (i : Fin xs.size) : fastCols[i.val]! = planes plans i := inkColumns i
end EFL13M33Three.TenTriangle44R13
