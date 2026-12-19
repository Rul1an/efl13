module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows28 : (List.range' 28 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row28 : checkRow xs plans matrix 28=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨28,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows28 28 (by decide))
theorem row29 : checkRow xs plans matrix 29=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨29,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows28 29 (by decide))
theorem row30 : checkRow xs plans matrix 30=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨30,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows28 30 (by decide))
theorem row31 : checkRow xs plans matrix 31=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨31,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows28 31 (by decide))
end EFL13M33Three.TenQuartet33R06P536
