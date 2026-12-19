module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows64 : (List.range' 64 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row64 : checkRow xs plans matrix 64=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨64,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 64 (by decide))
theorem row65 : checkRow xs plans matrix 65=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨65,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 65 (by decide))
theorem row66 : checkRow xs plans matrix 66=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨66,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 66 (by decide))
theorem row67 : checkRow xs plans matrix 67=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨67,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows64 67 (by decide))
end EFL13M33Three.TenQuartet33R06P536
