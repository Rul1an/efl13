module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows16 : (List.range' 16 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row16 : checkRow xs plans matrix 16=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨16,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows16 16 (by decide))
theorem row17 : checkRow xs plans matrix 17=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨17,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows16 17 (by decide))
theorem row18 : checkRow xs plans matrix 18=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨18,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows16 18 (by decide))
theorem row19 : checkRow xs plans matrix 19=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨19,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows16 19 (by decide))
end EFL13M33Three.TenQuartet33R06P536
