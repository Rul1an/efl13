module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows108 : (List.range' 108 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row108 : checkRow xs plans matrix 108=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨108,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows108 108 (by decide))
theorem row109 : checkRow xs plans matrix 109=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨109,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows108 109 (by decide))
theorem row110 : checkRow xs plans matrix 110=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨110,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows108 110 (by decide))
theorem row111 : checkRow xs plans matrix 111=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨111,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows108 111 (by decide))
end EFL13M33Three.TenQuartet33R06P536
