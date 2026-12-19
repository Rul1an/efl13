module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P524
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows52 : (List.range' 52 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row52 : checkRow xs plans matrix 52=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨52,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows52 52 (by decide))
theorem row53 : checkRow xs plans matrix 53=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨53,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows52 53 (by decide))
theorem row54 : checkRow xs plans matrix 54=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨54,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows52 54 (by decide))
theorem row55 : checkRow xs plans matrix 55=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨55,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows52 55 (by decide))
end EFL13M33Three.TenQuartet33R06P524
