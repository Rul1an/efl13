module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row100 : checkRow xs plans matrix 100=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨100,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row101 : checkRow xs plans matrix 101=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨101,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row102 : checkRow xs plans matrix 102=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨102,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row103 : checkRow xs plans matrix 103=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨103,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
