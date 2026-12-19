module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P56.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P56
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row28 : checkRow xs plans matrix 28=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨28,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row29 : checkRow xs plans matrix 29=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨29,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row30 : checkRow xs plans matrix 30=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨30,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row31 : checkRow xs plans matrix 31=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨31,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet33R06P56
