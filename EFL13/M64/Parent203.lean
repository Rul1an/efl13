module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent203
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,3),(1,5),(2,4),(3,14),(4,8),(5,8),(6,32),(7,1),(8,2),(9,32),(10,16),(11,16),(12,48)]
private theorem fromParent : baseCells (EFL66.models 203) = concreteCells := by decide +kernel
private def links : List Link := [
(1297,#v[2,6,0,3,4,5,1]),
(1313,#v[2,6,1,4,5,3,0]),
(1313,#v[2,6,1,4,3,5,0]),
(1262,#v[2,6,0,3,4,5,1]),
(1202,#v[2,6,4,1,5,3,0]),
(1202,#v[2,6,4,1,3,5,0]),
(1206,#v[2,6,3,1,4,5,0]),
(1086,#v[3,6,4,5,1,2,0]),
(1202,#v[2,4,6,1,5,3,0]),
(1297,#v[2,0,6,3,4,5,1]),
(1202,#v[2,4,6,1,3,5,0]),
(1206,#v[2,3,6,1,4,5,0]),
(1313,#v[2,1,6,4,5,3,0]),
(1086,#v[3,4,6,5,1,2,0]),
(1313,#v[2,1,6,4,3,5,0]),
(1262,#v[2,0,6,3,4,5,1]),
(1285,#v[4,6,1,2,5,3,0]),
(1303,#v[3,6,1,2,4,5,0]),
(1395,#v[2,0,1,6,4,5,3]),
(1285,#v[4,6,1,2,3,5,0]),
(1314,#v[3,6,0,2,4,5,1]),
(1341,#v[0,3,1,6,5,4,2]),
(1408,#v[3,0,1,6,5,4,2]),
(1091,#v[5,6,3,4,1,2,0]),
(1351,#v[0,2,3,6,4,5,1]),
(1341,#v[0,3,1,6,4,5,2]),
(1333,#v[0,3,1,6,4,5,2]),
(1408,#v[3,0,1,6,4,5,2]),
(1406,#v[3,0,1,6,4,5,2]),
(1286,#v[0,2,3,6,5,4,1]),
(1088,#v[3,4,5,6,1,2,0]),
(1286,#v[0,2,3,6,4,5,1]),
(1273,#v[0,2,3,6,4,5,1]),
(1172,#v[0,1,2,6,5,4,3]),
(1285,#v[4,1,6,2,5,3,0]),
(1084,#v[5,6,4,3,1,2,0]),
(1303,#v[3,1,6,2,4,5,0]),
(1172,#v[0,1,2,6,4,5,3]),
(1171,#v[0,1,2,6,4,5,3]),
(1285,#v[4,1,6,2,3,5,0]),
(1314,#v[3,0,6,2,4,5,1]),
(1341,#v[0,1,3,6,5,4,2]),
(1092,#v[3,4,5,6,1,2,0]),
(1091,#v[5,3,6,4,1,2,0]),
(1341,#v[0,1,3,6,4,5,2]),
(1333,#v[0,1,3,6,4,5,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 203) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 203 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent203
