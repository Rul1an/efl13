module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R10.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R10
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr88 : checkRow xs plans matrix 88=true := row_of_planes exactCols (⟨88,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft88 : orderedTriangles 115 matrix 88=true := ordered_of_quick (by decide +kernel)
theorem fr89 : checkRow xs plans matrix 89=true := row_of_planes exactCols (⟨89,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft89 : orderedTriangles 115 matrix 89=true := ordered_of_quick (by decide +kernel)
theorem fr90 : checkRow xs plans matrix 90=true := row_of_planes exactCols (⟨90,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft90 : orderedTriangles 115 matrix 90=true := ordered_of_quick (by decide +kernel)
theorem fr91 : checkRow xs plans matrix 91=true := row_of_planes exactCols (⟨91,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft91 : orderedTriangles 115 matrix 91=true := ordered_of_quick (by decide +kernel)
theorem fr92 : checkRow xs plans matrix 92=true := row_of_planes exactCols (⟨92,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft92 : orderedTriangles 115 matrix 92=true := ordered_of_quick (by decide +kernel)
theorem fr93 : checkRow xs plans matrix 93=true := row_of_planes exactCols (⟨93,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft93 : orderedTriangles 115 matrix 93=true := ordered_of_quick (by decide +kernel)
theorem fr94 : checkRow xs plans matrix 94=true := row_of_planes exactCols (⟨94,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft94 : orderedTriangles 115 matrix 94=true := ordered_of_quick (by decide +kernel)
theorem fr95 : checkRow xs plans matrix 95=true := row_of_planes exactCols (⟨95,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft95 : orderedTriangles 115 matrix 95=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R10
