module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P56.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P56
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row24 : checkRow xs plans matrix 24=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨24,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row25 : checkRow xs plans matrix 25=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨25,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row26 : checkRow xs plans matrix 26=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨26,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row27 : checkRow xs plans matrix 27=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨27,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet33R06P56
