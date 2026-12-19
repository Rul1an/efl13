module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P524
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows0 : (List.range' 0 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row0 : checkRow xs plans matrix 0=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨0,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 0 (by decide))
theorem row1 : checkRow xs plans matrix 1=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨1,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 1 (by decide))
theorem row2 : checkRow xs plans matrix 2=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨2,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 2 (by decide))
theorem row3 : checkRow xs plans matrix 3=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨3,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows0 3 (by decide))
end EFL13M33Three.TenQuartet33R06P524
