module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row96 : checkRow xs plans matrix 96=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨96,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row97 : checkRow xs plans matrix 97=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨97,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row98 : checkRow xs plans matrix 98=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨98,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row99 : checkRow xs plans matrix 99=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨99,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
