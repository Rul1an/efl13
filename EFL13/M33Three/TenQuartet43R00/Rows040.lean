module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row40 : checkRow xs plans matrix 40=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨40,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row41 : checkRow xs plans matrix 41=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨41,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row42 : checkRow xs plans matrix 42=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨42,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row43 : checkRow xs plans matrix 43=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨43,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
