module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R08.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R08
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows120 : (List.range' 120 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row120 : checkRow xs plans matrix 120=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨120,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows120 120 (by decide))
theorem row121 : checkRow xs plans matrix 121=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨121,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows120 121 (by decide))
theorem row122 : checkRow xs plans matrix 122=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨122,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows120 122 (by decide))
theorem row123 : checkRow xs plans matrix 123=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨123,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows120 123 (by decide))
end EFL13M33Three.TenQuartet43R08
