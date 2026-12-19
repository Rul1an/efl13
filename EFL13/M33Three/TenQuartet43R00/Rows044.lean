module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row44 : checkRow xs plans matrix 44=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨44,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row45 : checkRow xs plans matrix 45=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨45,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row46 : checkRow xs plans matrix 46=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨46,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row47 : checkRow xs plans matrix 47=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨47,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
