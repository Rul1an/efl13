module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row116 : checkRow xs plans matrix 116=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨116,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row117 : checkRow xs plans matrix 117=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨117,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row118 : checkRow xs plans matrix 118=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨118,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row119 : checkRow xs plans matrix 119=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨119,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
