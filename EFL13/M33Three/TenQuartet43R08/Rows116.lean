module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R08.InkColumns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R08
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem blockRows116 : (List.range' 116 4).all (fastRow xs fastCols matrix) = true := fastRows_of_quick (by decide +kernel)
theorem row116 : checkRow xs plans matrix 116=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨116,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows116 116 (by decide))
theorem row117 : checkRow xs plans matrix 117=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨117,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows116 117 (by decide))
theorem row118 : checkRow xs plans matrix 118=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨118,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows116 118 (by decide))
theorem row119 : checkRow xs plans matrix 119=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨119,by decide⟩ : Fin xs.size) (List.all_eq_true.mp blockRows116 119 (by decide))
end EFL13M33Three.TenQuartet43R08
