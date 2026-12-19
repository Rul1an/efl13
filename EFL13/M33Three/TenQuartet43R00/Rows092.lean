module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row92 : checkRow xs plans matrix 92=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨92,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row93 : checkRow xs plans matrix 93=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨93,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row94 : checkRow xs plans matrix 94=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨94,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row95 : checkRow xs plans matrix 95=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨95,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
