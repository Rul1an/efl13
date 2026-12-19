module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R13.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R13
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows48 : (List.range' 48 8).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem fr48 : checkRow xs plans matrix 48=true := row_of_planes exactCols (⟨48,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 48 (by decide))
theorem ft48 : orderedTriangles 116 matrix 48=true := ordered_of_quick (by decide +kernel)
theorem fr49 : checkRow xs plans matrix 49=true := row_of_planes exactCols (⟨49,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 49 (by decide))
theorem ft49 : orderedTriangles 116 matrix 49=true := ordered_of_quick (by decide +kernel)
theorem fr50 : checkRow xs plans matrix 50=true := row_of_planes exactCols (⟨50,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 50 (by decide))
theorem ft50 : orderedTriangles 116 matrix 50=true := ordered_of_quick (by decide +kernel)
theorem fr51 : checkRow xs plans matrix 51=true := row_of_planes exactCols (⟨51,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 51 (by decide))
theorem ft51 : orderedTriangles 116 matrix 51=true := ordered_of_quick (by decide +kernel)
theorem fr52 : checkRow xs plans matrix 52=true := row_of_planes exactCols (⟨52,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 52 (by decide))
theorem ft52 : orderedTriangles 116 matrix 52=true := ordered_of_quick (by decide +kernel)
theorem fr53 : checkRow xs plans matrix 53=true := row_of_planes exactCols (⟨53,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 53 (by decide))
theorem ft53 : orderedTriangles 116 matrix 53=true := ordered_of_quick (by decide +kernel)
theorem fr54 : checkRow xs plans matrix 54=true := row_of_planes exactCols (⟨54,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 54 (by decide))
theorem ft54 : orderedTriangles 116 matrix 54=true := ordered_of_quick (by decide +kernel)
theorem fr55 : checkRow xs plans matrix 55=true := row_of_planes exactCols (⟨55,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 55 (by decide))
theorem ft55 : orderedTriangles 116 matrix 55=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R13
