module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Columns

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row80 : checkRow xs plans matrix 80=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨80,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row81 : checkRow xs plans matrix 81=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨81,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row82 : checkRow xs plans matrix 82=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨82,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem row83 : checkRow xs plans matrix 83=true := row_of_planes (xs:=xs) (ps:=plans) (cols:=cols) (m:=matrix) exactCols (⟨83,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R00
