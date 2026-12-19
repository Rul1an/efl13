module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R14.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R14
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr112 : checkRow xs plans matrix 112=true := row_of_planes exactCols (⟨112,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft112 : orderedTriangles 117 matrix 112=true := ordered_of_quick (by decide +kernel)
theorem fr113 : checkRow xs plans matrix 113=true := row_of_planes exactCols (⟨113,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft113 : orderedTriangles 117 matrix 113=true := ordered_of_quick (by decide +kernel)
theorem fr114 : checkRow xs plans matrix 114=true := row_of_planes exactCols (⟨114,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft114 : orderedTriangles 117 matrix 114=true := ordered_of_quick (by decide +kernel)
theorem fr115 : checkRow xs plans matrix 115=true := row_of_planes exactCols (⟨115,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft115 : orderedTriangles 117 matrix 115=true := ordered_of_quick (by decide +kernel)
theorem fr116 : checkRow xs plans matrix 116=true := row_of_planes exactCols (⟨116,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft116 : orderedTriangles 117 matrix 116=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R14
