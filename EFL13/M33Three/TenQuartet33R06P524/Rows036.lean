module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P524
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows36 : (List.range' 36 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row36 : checkRow xs plans matrix 36=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨36,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows36 36 (by decide))
theorem row37 : checkRow xs plans matrix 37=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨37,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows36 37 (by decide))
theorem row38 : checkRow xs plans matrix 38=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨38,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows36 38 (by decide))
theorem row39 : checkRow xs plans matrix 39=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨39,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows36 39 (by decide))
end EFL13M33Three.TenQuartet33R06P524
