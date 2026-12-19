module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R10.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R10
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr104 : checkRow xs plans matrix 104=true := row_of_planes exactCols (⟨104,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft104 : orderedTriangles 115 matrix 104=true := ordered_of_quick (by decide +kernel)
theorem fr105 : checkRow xs plans matrix 105=true := row_of_planes exactCols (⟨105,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft105 : orderedTriangles 115 matrix 105=true := ordered_of_quick (by decide +kernel)
theorem fr106 : checkRow xs plans matrix 106=true := row_of_planes exactCols (⟨106,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft106 : orderedTriangles 115 matrix 106=true := ordered_of_quick (by decide +kernel)
theorem fr107 : checkRow xs plans matrix 107=true := row_of_planes exactCols (⟨107,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft107 : orderedTriangles 115 matrix 107=true := ordered_of_quick (by decide +kernel)
theorem fr108 : checkRow xs plans matrix 108=true := row_of_planes exactCols (⟨108,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft108 : orderedTriangles 115 matrix 108=true := ordered_of_quick (by decide +kernel)
theorem fr109 : checkRow xs plans matrix 109=true := row_of_planes exactCols (⟨109,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft109 : orderedTriangles 115 matrix 109=true := ordered_of_quick (by decide +kernel)
theorem fr110 : checkRow xs plans matrix 110=true := row_of_planes exactCols (⟨110,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft110 : orderedTriangles 115 matrix 110=true := ordered_of_quick (by decide +kernel)
theorem fr111 : checkRow xs plans matrix 111=true := row_of_planes exactCols (⟨111,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft111 : orderedTriangles 115 matrix 111=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R10
