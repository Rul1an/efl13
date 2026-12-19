module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows76 : (List.range' 76 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row76 : checkRow xs plans matrix 76=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨76,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows76 76 (by decide))
theorem row77 : checkRow xs plans matrix 77=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨77,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows76 77 (by decide))
theorem row78 : checkRow xs plans matrix 78=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨78,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows76 78 (by decide))
theorem row79 : checkRow xs plans matrix 79=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨79,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows76 79 (by decide))
end EFL13M33Three.TenQuartet33R06P536
