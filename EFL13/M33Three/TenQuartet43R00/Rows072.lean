module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row72 : checkRow xs plans matrix 72=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨72,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row73 : checkRow xs plans matrix 73=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨73,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row74 : checkRow xs plans matrix 74=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨74,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row75 : checkRow xs plans matrix 75=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨75,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
