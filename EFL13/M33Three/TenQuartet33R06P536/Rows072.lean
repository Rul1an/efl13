module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows72 : (List.range' 72 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row72 : checkRow xs plans matrix 72=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨72,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows72 72 (by decide))
theorem row73 : checkRow xs plans matrix 73=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨73,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows72 73 (by decide))
theorem row74 : checkRow xs plans matrix 74=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨74,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows72 74 (by decide))
theorem row75 : checkRow xs plans matrix 75=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨75,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows72 75 (by decide))
end EFL13M33Three.TenQuartet33R06P536
