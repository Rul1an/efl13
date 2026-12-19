module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle53R00.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle53R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr32 : checkRow xs plans matrix 32=true := row_of_planes exactCols (⟨32,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft32 : orderedTriangles 113 matrix 32=true := ordered_of_quick (by decide +kernel)
theorem fr33 : checkRow xs plans matrix 33=true := row_of_planes exactCols (⟨33,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft33 : orderedTriangles 113 matrix 33=true := ordered_of_quick (by decide +kernel)
theorem fr34 : checkRow xs plans matrix 34=true := row_of_planes exactCols (⟨34,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft34 : orderedTriangles 113 matrix 34=true := ordered_of_quick (by decide +kernel)
theorem fr35 : checkRow xs plans matrix 35=true := row_of_planes exactCols (⟨35,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft35 : orderedTriangles 113 matrix 35=true := ordered_of_quick (by decide +kernel)
theorem fr36 : checkRow xs plans matrix 36=true := row_of_planes exactCols (⟨36,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft36 : orderedTriangles 113 matrix 36=true := ordered_of_quick (by decide +kernel)
theorem fr37 : checkRow xs plans matrix 37=true := row_of_planes exactCols (⟨37,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft37 : orderedTriangles 113 matrix 37=true := ordered_of_quick (by decide +kernel)
theorem fr38 : checkRow xs plans matrix 38=true := row_of_planes exactCols (⟨38,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft38 : orderedTriangles 113 matrix 38=true := ordered_of_quick (by decide +kernel)
theorem fr39 : checkRow xs plans matrix 39=true := row_of_planes exactCols (⟨39,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft39 : orderedTriangles 113 matrix 39=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle53R00
