module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row84 : checkRow xs plans matrix 84=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨84,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row85 : checkRow xs plans matrix 85=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨85,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row86 : checkRow xs plans matrix 86=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨86,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row87 : checkRow xs plans matrix 87=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨87,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
