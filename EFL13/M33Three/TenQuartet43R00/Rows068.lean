module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row68 : checkRow xs plans matrix 68=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨68,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row69 : checkRow xs plans matrix 69=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨69,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row70 : checkRow xs plans matrix 70=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨70,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row71 : checkRow xs plans matrix 71=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨71,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
