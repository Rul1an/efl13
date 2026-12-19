module
public import EFL13.M33Three.TenTriangle44R00.Data
public import EFL13.M33Three.TriangleOrdered

@[expose] public section
namespace EFL13M33Three.TenTriangle44R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row0 : checkRow xs plans matrix 0=true := by decide +kernel
theorem hits0 : orderedTriangles 113 matrix 0=true := by decide +kernel
theorem row1 : checkRow xs plans matrix 1=true := by decide +kernel
theorem hits1 : orderedTriangles 113 matrix 1=true := by decide +kernel
theorem row2 : checkRow xs plans matrix 2=true := by decide +kernel
theorem hits2 : orderedTriangles 113 matrix 2=true := by decide +kernel
theorem row3 : checkRow xs plans matrix 3=true := by decide +kernel
theorem hits3 : orderedTriangles 113 matrix 3=true := by decide +kernel
theorem row4 : checkRow xs plans matrix 4=true := by decide +kernel
theorem hits4 : orderedTriangles 113 matrix 4=true := by decide +kernel
theorem row5 : checkRow xs plans matrix 5=true := by decide +kernel
theorem hits5 : orderedTriangles 113 matrix 5=true := by decide +kernel
theorem row6 : checkRow xs plans matrix 6=true := by decide +kernel
theorem hits6 : orderedTriangles 113 matrix 6=true := by decide +kernel
theorem row7 : checkRow xs plans matrix 7=true := by decide +kernel
theorem hits7 : orderedTriangles 113 matrix 7=true := by decide +kernel
end EFL13M33Three.TenTriangle44R00
