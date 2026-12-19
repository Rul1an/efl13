module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row36 : checkRow xs plans matrix 36=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨36,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row37 : checkRow xs plans matrix 37=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨37,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row38 : checkRow xs plans matrix 38=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨38,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row39 : checkRow xs plans matrix 39=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨39,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
