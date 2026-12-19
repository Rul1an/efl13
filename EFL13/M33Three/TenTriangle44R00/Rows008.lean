module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R00.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows8 : (List.range' 8 8).all (fastRow xs cols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row8 : checkRow xs plans matrix 8=true := row_of_planes exactCols (⟨8,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 8 (by decide))
theorem hits8 : orderedTriangles 113 matrix 8=true := ordered_of_quick (by decide +kernel)
theorem row9 : checkRow xs plans matrix 9=true := row_of_planes exactCols (⟨9,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 9 (by decide))
theorem hits9 : orderedTriangles 113 matrix 9=true := ordered_of_quick (by decide +kernel)
theorem row10 : checkRow xs plans matrix 10=true := row_of_planes exactCols (⟨10,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 10 (by decide))
theorem hits10 : orderedTriangles 113 matrix 10=true := ordered_of_quick (by decide +kernel)
theorem row11 : checkRow xs plans matrix 11=true := row_of_planes exactCols (⟨11,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 11 (by decide))
theorem hits11 : orderedTriangles 113 matrix 11=true := ordered_of_quick (by decide +kernel)
theorem row12 : checkRow xs plans matrix 12=true := row_of_planes exactCols (⟨12,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 12 (by decide))
theorem hits12 : orderedTriangles 113 matrix 12=true := ordered_of_quick (by decide +kernel)
theorem row13 : checkRow xs plans matrix 13=true := row_of_planes exactCols (⟨13,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 13 (by decide))
theorem hits13 : orderedTriangles 113 matrix 13=true := ordered_of_quick (by decide +kernel)
theorem row14 : checkRow xs plans matrix 14=true := row_of_planes exactCols (⟨14,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 14 (by decide))
theorem hits14 : orderedTriangles 113 matrix 14=true := ordered_of_quick (by decide +kernel)
theorem row15 : checkRow xs plans matrix 15=true := row_of_planes exactCols (⟨15,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 15 (by decide))
theorem hits15 : orderedTriangles 113 matrix 15=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R00
