module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row48 : checkRow xs plans matrix 48=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨48,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row49 : checkRow xs plans matrix 49=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨49,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row50 : checkRow xs plans matrix 50=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨50,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row51 : checkRow xs plans matrix 51=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨51,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
