module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows96 : (List.range' 96 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row96 : checkRow xs plans matrix 96=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨96,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 96 (by decide))
theorem row97 : checkRow xs plans matrix 97=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨97,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 97 (by decide))
theorem row98 : checkRow xs plans matrix 98=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨98,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 98 (by decide))
theorem row99 : checkRow xs plans matrix 99=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨99,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows96 99 (by decide))
end EFL13M33Three.TenQuartet33R06P536
