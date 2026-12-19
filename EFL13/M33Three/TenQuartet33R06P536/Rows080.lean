module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows80 : (List.range' 80 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row80 : checkRow xs plans matrix 80=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨80,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 80 (by decide))
theorem row81 : checkRow xs plans matrix 81=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨81,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 81 (by decide))
theorem row82 : checkRow xs plans matrix 82=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨82,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 82 (by decide))
theorem row83 : checkRow xs plans matrix 83=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨83,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows80 83 (by decide))
end EFL13M33Three.TenQuartet33R06P536
