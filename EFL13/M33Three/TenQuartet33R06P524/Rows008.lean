module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P524
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows8 : (List.range' 8 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row8 : checkRow xs plans matrix 8=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨8,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 8 (by decide))
theorem row9 : checkRow xs plans matrix 9=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨9,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 9 (by decide))
theorem row10 : checkRow xs plans matrix 10=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨10,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 10 (by decide))
theorem row11 : checkRow xs plans matrix 11=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨11,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows8 11 (by decide))
end EFL13M33Three.TenQuartet33R06P524
