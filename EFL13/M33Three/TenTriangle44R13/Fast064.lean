module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R13.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R13
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows64 : (List.range' 64 8).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem fr64 : checkRow xs plans matrix 64=true := row_of_planes exactCols (⟨64,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 64 (by decide))
theorem ft64 : orderedTriangles 116 matrix 64=true := ordered_of_quick (by decide +kernel)
theorem fr65 : checkRow xs plans matrix 65=true := row_of_planes exactCols (⟨65,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 65 (by decide))
theorem ft65 : orderedTriangles 116 matrix 65=true := ordered_of_quick (by decide +kernel)
theorem fr66 : checkRow xs plans matrix 66=true := row_of_planes exactCols (⟨66,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 66 (by decide))
theorem ft66 : orderedTriangles 116 matrix 66=true := ordered_of_quick (by decide +kernel)
theorem fr67 : checkRow xs plans matrix 67=true := row_of_planes exactCols (⟨67,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 67 (by decide))
theorem ft67 : orderedTriangles 116 matrix 67=true := ordered_of_quick (by decide +kernel)
theorem fr68 : checkRow xs plans matrix 68=true := row_of_planes exactCols (⟨68,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 68 (by decide))
theorem ft68 : orderedTriangles 116 matrix 68=true := ordered_of_quick (by decide +kernel)
theorem fr69 : checkRow xs plans matrix 69=true := row_of_planes exactCols (⟨69,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 69 (by decide))
theorem ft69 : orderedTriangles 116 matrix 69=true := ordered_of_quick (by decide +kernel)
theorem fr70 : checkRow xs plans matrix 70=true := row_of_planes exactCols (⟨70,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 70 (by decide))
theorem ft70 : orderedTriangles 116 matrix 70=true := ordered_of_quick (by decide +kernel)
theorem fr71 : checkRow xs plans matrix 71=true := row_of_planes exactCols (⟨71,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 71 (by decide))
theorem ft71 : orderedTriangles 116 matrix 71=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R13
