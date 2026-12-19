module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows60 : (List.range' 60 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row60 : checkRow xs plans matrix 60=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨60,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows60 60 (by decide))
theorem row61 : checkRow xs plans matrix 61=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨61,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows60 61 (by decide))
theorem row62 : checkRow xs plans matrix 62=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨62,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows60 62 (by decide))
theorem row63 : checkRow xs plans matrix 63=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨63,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows60 63 (by decide))
end EFL13M33Three.TenQuartet33R06P536
