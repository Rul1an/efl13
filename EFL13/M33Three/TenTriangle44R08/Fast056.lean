module
public import EFL13.Quick.TenRow
public import EFL13.Quick.TenTriple
public import EFL13.M33Three.TenTriangle44R08.Columns

@[expose] public section
namespace EFL13M33Three.TenTriangle44R08
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fr56 : checkRow xs plans matrix 56=true := row_of_planes exactCols (⟨56,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft56 : orderedTriangles 115 matrix 56=true := ordered_of_quick (by decide +kernel)
theorem fr57 : checkRow xs plans matrix 57=true := row_of_planes exactCols (⟨57,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft57 : orderedTriangles 115 matrix 57=true := ordered_of_quick (by decide +kernel)
theorem fr58 : checkRow xs plans matrix 58=true := row_of_planes exactCols (⟨58,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft58 : orderedTriangles 115 matrix 58=true := ordered_of_quick (by decide +kernel)
theorem fr59 : checkRow xs plans matrix 59=true := row_of_planes exactCols (⟨59,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft59 : orderedTriangles 115 matrix 59=true := ordered_of_quick (by decide +kernel)
theorem fr60 : checkRow xs plans matrix 60=true := row_of_planes exactCols (⟨60,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft60 : orderedTriangles 115 matrix 60=true := ordered_of_quick (by decide +kernel)
theorem fr61 : checkRow xs plans matrix 61=true := row_of_planes exactCols (⟨61,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft61 : orderedTriangles 115 matrix 61=true := ordered_of_quick (by decide +kernel)
theorem fr62 : checkRow xs plans matrix 62=true := row_of_planes exactCols (⟨62,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft62 : orderedTriangles 115 matrix 62=true := ordered_of_quick (by decide +kernel)
theorem fr63 : checkRow xs plans matrix 63=true := row_of_planes exactCols (⟨63,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem ft63 : orderedTriangles 115 matrix 63=true := ordered_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R08
