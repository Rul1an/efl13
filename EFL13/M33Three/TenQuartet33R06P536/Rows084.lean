module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows84 : (List.range' 84 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row84 : checkRow xs plans matrix 84=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨84,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows84 84 (by decide))
theorem row85 : checkRow xs plans matrix 85=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨85,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows84 85 (by decide))
theorem row86 : checkRow xs plans matrix 86=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨86,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows84 86 (by decide))
theorem row87 : checkRow xs plans matrix 87=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨87,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows84 87 (by decide))
end EFL13M33Three.TenQuartet33R06P536
