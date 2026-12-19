module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row76 : checkRow xs plans matrix 76=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨76,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row77 : checkRow xs plans matrix 77=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨77,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row78 : checkRow xs plans matrix 78=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨78,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row79 : checkRow xs plans matrix 79=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨79,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
