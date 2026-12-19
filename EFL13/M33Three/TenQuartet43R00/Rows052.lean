module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row52 : checkRow xs plans matrix 52=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨52,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row53 : checkRow xs plans matrix 53=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨53,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row54 : checkRow xs plans matrix 54=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨54,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row55 : checkRow xs plans matrix 55=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨55,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
