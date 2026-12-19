module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row56 : checkRow xs plans matrix 56=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨56,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row57 : checkRow xs plans matrix 57=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨57,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row58 : checkRow xs plans matrix 58=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨58,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row59 : checkRow xs plans matrix 59=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨59,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
