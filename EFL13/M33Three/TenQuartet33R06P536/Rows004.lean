module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows4 : (List.range' 4 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row4 : checkRow xs plans matrix 4=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨4,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows4 4 (by decide))
theorem row5 : checkRow xs plans matrix 5=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨5,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows4 5 (by decide))
theorem row6 : checkRow xs plans matrix 6=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨6,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows4 6 (by decide))
theorem row7 : checkRow xs plans matrix 7=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨7,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows4 7 (by decide))
end EFL13M33Three.TenQuartet33R06P536
