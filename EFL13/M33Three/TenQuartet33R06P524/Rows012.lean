module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P524
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows12 : (List.range' 12 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row12 : checkRow xs plans matrix 12=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨12,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows12 12 (by decide))
theorem row13 : checkRow xs plans matrix 13=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨13,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows12 13 (by decide))
theorem row14 : checkRow xs plans matrix 14=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨14,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows12 14 (by decide))
theorem row15 : checkRow xs plans matrix 15=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨15,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows12 15 (by decide))
end EFL13M33Three.TenQuartet33R06P524
