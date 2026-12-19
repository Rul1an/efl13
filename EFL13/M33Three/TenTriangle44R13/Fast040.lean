module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R13.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R13
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows40 : (List.range' 40 8).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem fr40 : checkRow xs plans matrix 40=true := row_of_planes exactCols (⟨40,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 40 (by decide))
theorem ft40 : orderedTriangles 116 matrix 40=true := ordered_of_quick (by decide +kernel)
theorem fr41 : checkRow xs plans matrix 41=true := row_of_planes exactCols (⟨41,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 41 (by decide))
theorem ft41 : orderedTriangles 116 matrix 41=true := ordered_of_quick (by decide +kernel)
theorem fr42 : checkRow xs plans matrix 42=true := row_of_planes exactCols (⟨42,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 42 (by decide))
theorem ft42 : orderedTriangles 116 matrix 42=true := ordered_of_quick (by decide +kernel)
theorem fr43 : checkRow xs plans matrix 43=true := row_of_planes exactCols (⟨43,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 43 (by decide))
theorem ft43 : orderedTriangles 116 matrix 43=true := ordered_of_quick (by decide +kernel)
theorem fr44 : checkRow xs plans matrix 44=true := row_of_planes exactCols (⟨44,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 44 (by decide))
theorem ft44 : orderedTriangles 116 matrix 44=true := ordered_of_quick (by decide +kernel)
theorem fr45 : checkRow xs plans matrix 45=true := row_of_planes exactCols (⟨45,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 45 (by decide))
theorem ft45 : orderedTriangles 116 matrix 45=true := ordered_of_quick (by decide +kernel)
theorem fr46 : checkRow xs plans matrix 46=true := row_of_planes exactCols (⟨46,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 46 (by decide))
theorem ft46 : orderedTriangles 116 matrix 46=true := ordered_of_quick (by decide +kernel)
theorem fr47 : checkRow xs plans matrix 47=true := row_of_planes exactCols (⟨47,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 47 (by decide))
theorem ft47 : orderedTriangles 116 matrix 47=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R13
