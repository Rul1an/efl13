module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R13.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R13
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows56 : (List.range' 56 8).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem fr56 : checkRow xs plans matrix 56=true := row_of_planes exactCols (⟨56,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 56 (by decide))
theorem ft56 : orderedTriangles 116 matrix 56=true := ordered_of_quick (by decide +kernel)
theorem fr57 : checkRow xs plans matrix 57=true := row_of_planes exactCols (⟨57,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 57 (by decide))
theorem ft57 : orderedTriangles 116 matrix 57=true := ordered_of_quick (by decide +kernel)
theorem fr58 : checkRow xs plans matrix 58=true := row_of_planes exactCols (⟨58,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 58 (by decide))
theorem ft58 : orderedTriangles 116 matrix 58=true := ordered_of_quick (by decide +kernel)
theorem fr59 : checkRow xs plans matrix 59=true := row_of_planes exactCols (⟨59,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 59 (by decide))
theorem ft59 : orderedTriangles 116 matrix 59=true := ordered_of_quick (by decide +kernel)
theorem fr60 : checkRow xs plans matrix 60=true := row_of_planes exactCols (⟨60,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 60 (by decide))
theorem ft60 : orderedTriangles 116 matrix 60=true := ordered_of_quick (by decide +kernel)
theorem fr61 : checkRow xs plans matrix 61=true := row_of_planes exactCols (⟨61,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 61 (by decide))
theorem ft61 : orderedTriangles 116 matrix 61=true := ordered_of_quick (by decide +kernel)
theorem fr62 : checkRow xs plans matrix 62=true := row_of_planes exactCols (⟨62,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 62 (by decide))
theorem ft62 : orderedTriangles 116 matrix 62=true := ordered_of_quick (by decide +kernel)
theorem fr63 : checkRow xs plans matrix 63=true := row_of_planes exactCols (⟨63,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 63 (by decide))
theorem ft63 : orderedTriangles 116 matrix 63=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R13
