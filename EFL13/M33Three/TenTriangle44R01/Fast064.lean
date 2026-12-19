module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R01.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R01
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr64 : checkRow xs plans matrix 64=true := row_of_planes exactCols (⟨64,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft64 : orderedTriangles 113 matrix 64=true := ordered_of_quick (by decide +kernel)
theorem fr65 : checkRow xs plans matrix 65=true := row_of_planes exactCols (⟨65,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft65 : orderedTriangles 113 matrix 65=true := ordered_of_quick (by decide +kernel)
theorem fr66 : checkRow xs plans matrix 66=true := row_of_planes exactCols (⟨66,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft66 : orderedTriangles 113 matrix 66=true := ordered_of_quick (by decide +kernel)
theorem fr67 : checkRow xs plans matrix 67=true := row_of_planes exactCols (⟨67,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft67 : orderedTriangles 113 matrix 67=true := ordered_of_quick (by decide +kernel)
theorem fr68 : checkRow xs plans matrix 68=true := row_of_planes exactCols (⟨68,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft68 : orderedTriangles 113 matrix 68=true := ordered_of_quick (by decide +kernel)
theorem fr69 : checkRow xs plans matrix 69=true := row_of_planes exactCols (⟨69,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft69 : orderedTriangles 113 matrix 69=true := ordered_of_quick (by decide +kernel)
theorem fr70 : checkRow xs plans matrix 70=true := row_of_planes exactCols (⟨70,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft70 : orderedTriangles 113 matrix 70=true := ordered_of_quick (by decide +kernel)
theorem fr71 : checkRow xs plans matrix 71=true := row_of_planes exactCols (⟨71,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft71 : orderedTriangles 113 matrix 71=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R01
