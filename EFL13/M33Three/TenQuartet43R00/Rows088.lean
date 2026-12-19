module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row88 : checkRow xs plans matrix 88=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨88,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row89 : checkRow xs plans matrix 89=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨89,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row90 : checkRow xs plans matrix 90=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨90,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row91 : checkRow xs plans matrix 91=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨91,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
