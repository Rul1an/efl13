module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows100 : (List.range' 100 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row100 : checkRow xs plans matrix 100=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨100,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows100 100 (by decide))
theorem row101 : checkRow xs plans matrix 101=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨101,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows100 101 (by decide))
theorem row102 : checkRow xs plans matrix 102=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨102,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows100 102 (by decide))
theorem row103 : checkRow xs plans matrix 103=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨103,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows100 103 (by decide))
end EFL13M33Three.TenQuartet33R06P536
