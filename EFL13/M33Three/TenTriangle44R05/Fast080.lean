module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R05.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R05
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr80 : checkRow xs plans matrix 80=true := row_of_planes exactCols (⟨80,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft80 : orderedTriangles 114 matrix 80=true := ordered_of_quick (by decide +kernel)
theorem fr81 : checkRow xs plans matrix 81=true := row_of_planes exactCols (⟨81,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft81 : orderedTriangles 114 matrix 81=true := ordered_of_quick (by decide +kernel)
theorem fr82 : checkRow xs plans matrix 82=true := row_of_planes exactCols (⟨82,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft82 : orderedTriangles 114 matrix 82=true := ordered_of_quick (by decide +kernel)
theorem fr83 : checkRow xs plans matrix 83=true := row_of_planes exactCols (⟨83,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft83 : orderedTriangles 114 matrix 83=true := ordered_of_quick (by decide +kernel)
theorem fr84 : checkRow xs plans matrix 84=true := row_of_planes exactCols (⟨84,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft84 : orderedTriangles 114 matrix 84=true := ordered_of_quick (by decide +kernel)
theorem fr85 : checkRow xs plans matrix 85=true := row_of_planes exactCols (⟨85,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft85 : orderedTriangles 114 matrix 85=true := ordered_of_quick (by decide +kernel)
theorem fr86 : checkRow xs plans matrix 86=true := row_of_planes exactCols (⟨86,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft86 : orderedTriangles 114 matrix 86=true := ordered_of_quick (by decide +kernel)
theorem fr87 : checkRow xs plans matrix 87=true := row_of_planes exactCols (⟨87,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft87 : orderedTriangles 114 matrix 87=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R05
