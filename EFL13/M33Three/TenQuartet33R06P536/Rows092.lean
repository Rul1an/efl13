module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows92 : (List.range' 92 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row92 : checkRow xs plans matrix 92=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨92,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows92 92 (by decide))
theorem row93 : checkRow xs plans matrix 93=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨93,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows92 93 (by decide))
theorem row94 : checkRow xs plans matrix 94=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨94,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows92 94 (by decide))
theorem row95 : checkRow xs plans matrix 95=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨95,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows92 95 (by decide))
end EFL13M33Three.TenQuartet33R06P536
