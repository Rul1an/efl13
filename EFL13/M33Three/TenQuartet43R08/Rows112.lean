module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R08.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R08
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows112 : (List.range' 112 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row112 : checkRow xs plans matrix 112=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨112,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows112 112 (by decide))
theorem row113 : checkRow xs plans matrix 113=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨113,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows112 113 (by decide))
theorem row114 : checkRow xs plans matrix 114=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨114,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows112 114 (by decide))
theorem row115 : checkRow xs plans matrix 115=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨115,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows112 115 (by decide))
end EFL13M33Three.TenQuartet43R08
