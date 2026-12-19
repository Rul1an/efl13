module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows104 : (List.range' 104 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row104 : checkRow xs plans matrix 104=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨104,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows104 104 (by decide))
theorem row105 : checkRow xs plans matrix 105=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨105,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows104 105 (by decide))
theorem row106 : checkRow xs plans matrix 106=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨106,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows104 106 (by decide))
theorem row107 : checkRow xs plans matrix 107=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨107,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows104 107 (by decide))
end EFL13M33Three.TenQuartet33R06P536
