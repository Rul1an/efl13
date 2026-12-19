module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle53R00.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle53R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr24 : checkRow xs plans matrix 24=true := row_of_planes exactCols (⟨24,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft24 : orderedTriangles 113 matrix 24=true := ordered_of_quick (by decide +kernel)
theorem fr25 : checkRow xs plans matrix 25=true := row_of_planes exactCols (⟨25,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft25 : orderedTriangles 113 matrix 25=true := ordered_of_quick (by decide +kernel)
theorem fr26 : checkRow xs plans matrix 26=true := row_of_planes exactCols (⟨26,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft26 : orderedTriangles 113 matrix 26=true := ordered_of_quick (by decide +kernel)
theorem fr27 : checkRow xs plans matrix 27=true := row_of_planes exactCols (⟨27,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft27 : orderedTriangles 113 matrix 27=true := ordered_of_quick (by decide +kernel)
theorem fr28 : checkRow xs plans matrix 28=true := row_of_planes exactCols (⟨28,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft28 : orderedTriangles 113 matrix 28=true := ordered_of_quick (by decide +kernel)
theorem fr29 : checkRow xs plans matrix 29=true := row_of_planes exactCols (⟨29,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft29 : orderedTriangles 113 matrix 29=true := ordered_of_quick (by decide +kernel)
theorem fr30 : checkRow xs plans matrix 30=true := row_of_planes exactCols (⟨30,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft30 : orderedTriangles 113 matrix 30=true := ordered_of_quick (by decide +kernel)
theorem fr31 : checkRow xs plans matrix 31=true := row_of_planes exactCols (⟨31,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft31 : orderedTriangles 113 matrix 31=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle53R00
