module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R04.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R04
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr72 : checkRow xs plans matrix 72=true := row_of_planes exactCols (⟨72,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft72 : orderedTriangles 114 matrix 72=true := ordered_of_quick (by decide +kernel)
theorem fr73 : checkRow xs plans matrix 73=true := row_of_planes exactCols (⟨73,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft73 : orderedTriangles 114 matrix 73=true := ordered_of_quick (by decide +kernel)
theorem fr74 : checkRow xs plans matrix 74=true := row_of_planes exactCols (⟨74,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft74 : orderedTriangles 114 matrix 74=true := ordered_of_quick (by decide +kernel)
theorem fr75 : checkRow xs plans matrix 75=true := row_of_planes exactCols (⟨75,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft75 : orderedTriangles 114 matrix 75=true := ordered_of_quick (by decide +kernel)
theorem fr76 : checkRow xs plans matrix 76=true := row_of_planes exactCols (⟨76,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft76 : orderedTriangles 114 matrix 76=true := ordered_of_quick (by decide +kernel)
theorem fr77 : checkRow xs plans matrix 77=true := row_of_planes exactCols (⟨77,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft77 : orderedTriangles 114 matrix 77=true := ordered_of_quick (by decide +kernel)
theorem fr78 : checkRow xs plans matrix 78=true := row_of_planes exactCols (⟨78,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft78 : orderedTriangles 114 matrix 78=true := ordered_of_quick (by decide +kernel)
theorem fr79 : checkRow xs plans matrix 79=true := row_of_planes exactCols (⟨79,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft79 : orderedTriangles 114 matrix 79=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R04
