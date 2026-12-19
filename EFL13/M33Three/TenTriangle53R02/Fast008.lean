module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle53R02.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle53R02
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr8 : checkRow xs plans matrix 8=true := row_of_planes exactCols (⟨8,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft8 : orderedTriangles 113 matrix 8=true := ordered_of_quick (by decide +kernel)
theorem fr9 : checkRow xs plans matrix 9=true := row_of_planes exactCols (⟨9,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft9 : orderedTriangles 113 matrix 9=true := ordered_of_quick (by decide +kernel)
theorem fr10 : checkRow xs plans matrix 10=true := row_of_planes exactCols (⟨10,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft10 : orderedTriangles 113 matrix 10=true := ordered_of_quick (by decide +kernel)
theorem fr11 : checkRow xs plans matrix 11=true := row_of_planes exactCols (⟨11,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft11 : orderedTriangles 113 matrix 11=true := ordered_of_quick (by decide +kernel)
theorem fr12 : checkRow xs plans matrix 12=true := row_of_planes exactCols (⟨12,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft12 : orderedTriangles 113 matrix 12=true := ordered_of_quick (by decide +kernel)
theorem fr13 : checkRow xs plans matrix 13=true := row_of_planes exactCols (⟨13,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft13 : orderedTriangles 113 matrix 13=true := ordered_of_quick (by decide +kernel)
theorem fr14 : checkRow xs plans matrix 14=true := row_of_planes exactCols (⟨14,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft14 : orderedTriangles 113 matrix 14=true := ordered_of_quick (by decide +kernel)
theorem fr15 : checkRow xs plans matrix 15=true := row_of_planes exactCols (⟨15,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft15 : orderedTriangles 113 matrix 15=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle53R02
