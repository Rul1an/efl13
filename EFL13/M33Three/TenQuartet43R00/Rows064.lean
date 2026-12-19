module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row64 : checkRow xs plans matrix 64=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨64,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row65 : checkRow xs plans matrix 65=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨65,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row66 : checkRow xs plans matrix 66=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨66,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row67 : checkRow xs plans matrix 67=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨67,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
