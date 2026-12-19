module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row104 : checkRow xs plans matrix 104=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨104,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row105 : checkRow xs plans matrix 105=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨105,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row106 : checkRow xs plans matrix 106=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨106,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row107 : checkRow xs plans matrix 107=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨107,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
