module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R13.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R13
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows80 : (List.range' 80 8).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem fr80 : checkRow xs plans matrix 80=true := row_of_planes exactCols (⟨80,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 80 (by decide))
theorem ft80 : orderedTriangles 116 matrix 80=true := ordered_of_quick (by decide +kernel)
theorem fr81 : checkRow xs plans matrix 81=true := row_of_planes exactCols (⟨81,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 81 (by decide))
theorem ft81 : orderedTriangles 116 matrix 81=true := ordered_of_quick (by decide +kernel)
theorem fr82 : checkRow xs plans matrix 82=true := row_of_planes exactCols (⟨82,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 82 (by decide))
theorem ft82 : orderedTriangles 116 matrix 82=true := ordered_of_quick (by decide +kernel)
theorem fr83 : checkRow xs plans matrix 83=true := row_of_planes exactCols (⟨83,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 83 (by decide))
theorem ft83 : orderedTriangles 116 matrix 83=true := ordered_of_quick (by decide +kernel)
theorem fr84 : checkRow xs plans matrix 84=true := row_of_planes exactCols (⟨84,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 84 (by decide))
theorem ft84 : orderedTriangles 116 matrix 84=true := ordered_of_quick (by decide +kernel)
theorem fr85 : checkRow xs plans matrix 85=true := row_of_planes exactCols (⟨85,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 85 (by decide))
theorem ft85 : orderedTriangles 116 matrix 85=true := ordered_of_quick (by decide +kernel)
theorem fr86 : checkRow xs plans matrix 86=true := row_of_planes exactCols (⟨86,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 86 (by decide))
theorem ft86 : orderedTriangles 116 matrix 86=true := ordered_of_quick (by decide +kernel)
theorem fr87 : checkRow xs plans matrix 87=true := row_of_planes exactCols (⟨87,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 87 (by decide))
theorem ft87 : orderedTriangles 116 matrix 87=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R13
