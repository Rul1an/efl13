module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows68 : (List.range' 68 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row68 : checkRow xs plans matrix 68=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨68,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows68 68 (by decide))
theorem row69 : checkRow xs plans matrix 69=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨69,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows68 69 (by decide))
theorem row70 : checkRow xs plans matrix 70=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨70,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows68 70 (by decide))
theorem row71 : checkRow xs plans matrix 71=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨71,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows68 71 (by decide))
end EFL13M33Three.TenQuartet33R06P536
