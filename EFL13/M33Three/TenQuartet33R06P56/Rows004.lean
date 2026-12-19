module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P56.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P56
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row4 : checkRow xs plans matrix 4=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨4,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row5 : checkRow xs plans matrix 5=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨5,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row6 : checkRow xs plans matrix 6=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨6,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row7 : checkRow xs plans matrix 7=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨7,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet33R06P56
