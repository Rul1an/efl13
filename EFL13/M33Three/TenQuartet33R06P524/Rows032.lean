module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P524
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows32 : (List.range' 32 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row32 : checkRow xs plans matrix 32=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨32,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows32 32 (by decide))
theorem row33 : checkRow xs plans matrix 33=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨33,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows32 33 (by decide))
theorem row34 : checkRow xs plans matrix 34=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨34,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows32 34 (by decide))
theorem row35 : checkRow xs plans matrix 35=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨35,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows32 35 (by decide))
end EFL13M33Three.TenQuartet33R06P524
