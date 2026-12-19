module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row112 : checkRow xs plans matrix 112=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨112,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row113 : checkRow xs plans matrix 113=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨113,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row114 : checkRow xs plans matrix 114=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨114,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row115 : checkRow xs plans matrix 115=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨115,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
