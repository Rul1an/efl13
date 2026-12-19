module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows88 : (List.range' 88 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row88 : checkRow xs plans matrix 88=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨88,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows88 88 (by decide))
theorem row89 : checkRow xs plans matrix 89=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨89,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows88 89 (by decide))
theorem row90 : checkRow xs plans matrix 90=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨90,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows88 90 (by decide))
theorem row91 : checkRow xs plans matrix 91=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨91,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows88 91 (by decide))
end EFL13M33Three.TenQuartet33R06P536
