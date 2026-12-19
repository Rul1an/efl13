module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row60 : checkRow xs plans matrix 60=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨60,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row61 : checkRow xs plans matrix 61=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨61,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row62 : checkRow xs plans matrix 62=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨62,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row63 : checkRow xs plans matrix 63=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨63,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
