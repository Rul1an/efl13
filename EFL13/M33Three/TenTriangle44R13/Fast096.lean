module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R13.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R13
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows96 : (List.range' 96 8).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem fr96 : checkRow xs plans matrix 96=true := row_of_planes exactCols (⟨96,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 96 (by decide))
theorem ft96 : orderedTriangles 116 matrix 96=true := ordered_of_quick (by decide +kernel)
theorem fr97 : checkRow xs plans matrix 97=true := row_of_planes exactCols (⟨97,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 97 (by decide))
theorem ft97 : orderedTriangles 116 matrix 97=true := ordered_of_quick (by decide +kernel)
theorem fr98 : checkRow xs plans matrix 98=true := row_of_planes exactCols (⟨98,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 98 (by decide))
theorem ft98 : orderedTriangles 116 matrix 98=true := ordered_of_quick (by decide +kernel)
theorem fr99 : checkRow xs plans matrix 99=true := row_of_planes exactCols (⟨99,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 99 (by decide))
theorem ft99 : orderedTriangles 116 matrix 99=true := ordered_of_quick (by decide +kernel)
theorem fr100 : checkRow xs plans matrix 100=true := row_of_planes exactCols (⟨100,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 100 (by decide))
theorem ft100 : orderedTriangles 116 matrix 100=true := ordered_of_quick (by decide +kernel)
theorem fr101 : checkRow xs plans matrix 101=true := row_of_planes exactCols (⟨101,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 101 (by decide))
theorem ft101 : orderedTriangles 116 matrix 101=true := ordered_of_quick (by decide +kernel)
theorem fr102 : checkRow xs plans matrix 102=true := row_of_planes exactCols (⟨102,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 102 (by decide))
theorem ft102 : orderedTriangles 116 matrix 102=true := ordered_of_quick (by decide +kernel)
theorem fr103 : checkRow xs plans matrix 103=true := row_of_planes exactCols (⟨103,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 103 (by decide))
theorem ft103 : orderedTriangles 116 matrix 103=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R13
