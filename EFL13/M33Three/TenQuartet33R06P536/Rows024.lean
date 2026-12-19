module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows24 : (List.range' 24 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row24 : checkRow xs plans matrix 24=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨24,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows24 24 (by decide))
theorem row25 : checkRow xs plans matrix 25=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨25,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows24 25 (by decide))
theorem row26 : checkRow xs plans matrix 26=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨26,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows24 26 (by decide))
theorem row27 : checkRow xs plans matrix 27=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨27,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows24 27 (by decide))
end EFL13M33Three.TenQuartet33R06P536
