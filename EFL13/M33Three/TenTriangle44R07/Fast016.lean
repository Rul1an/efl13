module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R07.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R07
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr16 : checkRow xs plans matrix 16=true := row_of_planes exactCols (⟨16,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft16 : orderedTriangles 115 matrix 16=true := ordered_of_quick (by decide +kernel)
theorem fr17 : checkRow xs plans matrix 17=true := row_of_planes exactCols (⟨17,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft17 : orderedTriangles 115 matrix 17=true := ordered_of_quick (by decide +kernel)
theorem fr18 : checkRow xs plans matrix 18=true := row_of_planes exactCols (⟨18,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft18 : orderedTriangles 115 matrix 18=true := ordered_of_quick (by decide +kernel)
theorem fr19 : checkRow xs plans matrix 19=true := row_of_planes exactCols (⟨19,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft19 : orderedTriangles 115 matrix 19=true := ordered_of_quick (by decide +kernel)
theorem fr20 : checkRow xs plans matrix 20=true := row_of_planes exactCols (⟨20,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft20 : orderedTriangles 115 matrix 20=true := ordered_of_quick (by decide +kernel)
theorem fr21 : checkRow xs plans matrix 21=true := row_of_planes exactCols (⟨21,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft21 : orderedTriangles 115 matrix 21=true := ordered_of_quick (by decide +kernel)
theorem fr22 : checkRow xs plans matrix 22=true := row_of_planes exactCols (⟨22,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft22 : orderedTriangles 115 matrix 22=true := ordered_of_quick (by decide +kernel)
theorem fr23 : checkRow xs plans matrix 23=true := row_of_planes exactCols (⟨23,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft23 : orderedTriangles 115 matrix 23=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R07
