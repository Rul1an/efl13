module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows56 : (List.range' 56 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row56 : checkRow xs plans matrix 56=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨56,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 56 (by decide))
theorem row57 : checkRow xs plans matrix 57=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨57,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 57 (by decide))
theorem row58 : checkRow xs plans matrix 58=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨58,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 58 (by decide))
theorem row59 : checkRow xs plans matrix 59=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨59,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows56 59 (by decide))
end EFL13M33Three.TenQuartet33R06P536
