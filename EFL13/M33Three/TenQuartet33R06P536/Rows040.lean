module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows40 : (List.range' 40 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row40 : checkRow xs plans matrix 40=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨40,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 40 (by decide))
theorem row41 : checkRow xs plans matrix 41=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨41,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 41 (by decide))
theorem row42 : checkRow xs plans matrix 42=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨42,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 42 (by decide))
theorem row43 : checkRow xs plans matrix 43=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨43,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows40 43 (by decide))
end EFL13M33Three.TenQuartet33R06P536
