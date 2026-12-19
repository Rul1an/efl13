module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P524
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows48 : (List.range' 48 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row48 : checkRow xs plans matrix 48=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨48,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 48 (by decide))
theorem row49 : checkRow xs plans matrix 49=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨49,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 49 (by decide))
theorem row50 : checkRow xs plans matrix 50=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨50,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 50 (by decide))
theorem row51 : checkRow xs plans matrix 51=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨51,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows48 51 (by decide))
end EFL13M33Three.TenQuartet33R06P524
