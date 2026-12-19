module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows20 : (List.range' 20 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row20 : checkRow xs plans matrix 20=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨20,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows20 20 (by decide))
theorem row21 : checkRow xs plans matrix 21=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨21,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows20 21 (by decide))
theorem row22 : checkRow xs plans matrix 22=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨22,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows20 22 (by decide))
theorem row23 : checkRow xs plans matrix 23=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨23,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows20 23 (by decide))
end EFL13M33Three.TenQuartet33R06P536
