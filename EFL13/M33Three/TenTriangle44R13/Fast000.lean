module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R13.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R13
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows0 : (List.range' 0 8).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem fr0 : checkRow xs plans matrix 0=true := row_of_planes exactCols (⟨0,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 0 (by decide))
theorem ft0 : orderedTriangles 116 matrix 0=true := ordered_of_quick (by decide +kernel)
theorem fr1 : checkRow xs plans matrix 1=true := row_of_planes exactCols (⟨1,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 1 (by decide))
theorem ft1 : orderedTriangles 116 matrix 1=true := ordered_of_quick (by decide +kernel)
theorem fr2 : checkRow xs plans matrix 2=true := row_of_planes exactCols (⟨2,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 2 (by decide))
theorem ft2 : orderedTriangles 116 matrix 2=true := ordered_of_quick (by decide +kernel)
theorem fr3 : checkRow xs plans matrix 3=true := row_of_planes exactCols (⟨3,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 3 (by decide))
theorem ft3 : orderedTriangles 116 matrix 3=true := ordered_of_quick (by decide +kernel)
theorem fr4 : checkRow xs plans matrix 4=true := row_of_planes exactCols (⟨4,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 4 (by decide))
theorem ft4 : orderedTriangles 116 matrix 4=true := ordered_of_quick (by decide +kernel)
theorem fr5 : checkRow xs plans matrix 5=true := row_of_planes exactCols (⟨5,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 5 (by decide))
theorem ft5 : orderedTriangles 116 matrix 5=true := ordered_of_quick (by decide +kernel)
theorem fr6 : checkRow xs plans matrix 6=true := row_of_planes exactCols (⟨6,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 6 (by decide))
theorem ft6 : orderedTriangles 116 matrix 6=true := ordered_of_quick (by decide +kernel)
theorem fr7 : checkRow xs plans matrix 7=true := row_of_planes exactCols (⟨7,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 7 (by decide))
theorem ft7 : orderedTriangles 116 matrix 7=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R13
