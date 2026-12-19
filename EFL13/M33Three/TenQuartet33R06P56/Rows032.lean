module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P56.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P56
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row32 : checkRow xs plans matrix 32=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨32,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row33 : checkRow xs plans matrix 33=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨33,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row34 : checkRow xs plans matrix 34=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨34,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row35 : checkRow xs plans matrix 35=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨35,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet33R06P56
