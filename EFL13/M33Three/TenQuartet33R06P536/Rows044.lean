module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows44 : (List.range' 44 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row44 : checkRow xs plans matrix 44=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨44,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows44 44 (by decide))
theorem row45 : checkRow xs plans matrix 45=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨45,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows44 45 (by decide))
theorem row46 : checkRow xs plans matrix 46=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨46,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows44 46 (by decide))
theorem row47 : checkRow xs plans matrix 47=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨47,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows44 47 (by decide))
end EFL13M33Three.TenQuartet33R06P536
