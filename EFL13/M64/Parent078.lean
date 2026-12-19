module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent078
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,8),(2,20),(3,16),(4,18),(5,2),(6,3),(7,32),(8,32),(9,32),(10,8),(11,4),(12,9)]
private theorem fromParent : baseCells (EFL66.models 78) = concreteCells := by decide +kernel
private def links : List Link := [
(1283,#v[6,3,2,4,0,5,1]),
(1391,#v[0,3,6,2,4,5,1]),
(1407,#v[0,2,6,3,4,5,1]),
(1381,#v[0,3,6,2,5,4,1]),
(1302,#v[6,3,2,5,0,4,1]),
(1270,#v[6,3,2,5,0,4,1]),
(1195,#v[0,1,2,3,4,5,6]),
(1366,#v[1,0,6,4,3,5,2]),
(1305,#v[3,0,6,4,2,5,1]),
(1391,#v[0,6,3,2,4,5,1]),
(1130,#v[0,1,2,3,4,5,6]),
(1338,#v[6,2,3,4,0,5,1]),
(1283,#v[6,2,3,4,0,5,1]),
(1142,#v[0,1,2,3,4,5,6]),
(1338,#v[6,3,2,4,0,5,1]),
(1130,#v[0,2,1,3,4,5,6]),
(1305,#v[3,6,0,4,2,5,1]),
(1209,#v[0,2,1,3,4,5,6]),
(1369,#v[6,1,2,3,4,5,0]),
(1381,#v[0,6,3,2,5,4,1]),
(1407,#v[0,6,2,3,4,5,1]),
(1209,#v[0,1,2,3,4,5,6]),
(1304,#v[3,0,6,5,2,4,1]),
(1371,#v[1,0,4,6,3,5,2]),
(1195,#v[0,2,1,3,4,5,6]),
(1106,#v[0,1,2,3,4,5,6]),
(1324,#v[6,2,4,5,1,3,0]),
(1346,#v[6,2,3,5,0,4,1]),
(1356,#v[3,0,4,6,2,5,1]),
(1270,#v[6,2,3,5,0,4,1]),
(1302,#v[6,2,3,5,0,4,1]),
(1324,#v[6,4,2,5,1,3,0]),
(1113,#v[0,1,2,3,4,5,6]),
(1356,#v[3,4,0,6,2,5,1]),
(1304,#v[3,6,0,5,2,4,1]),
(1106,#v[0,2,1,3,4,5,6]),
(1371,#v[1,4,0,6,3,5,2]),
(1359,#v[6,1,2,5,4,3,0]),
(1370,#v[1,0,4,6,3,5,2]),
(1418,#v[0,2,3,6,4,5,1]),
(1366,#v[1,6,0,4,3,5,2]),
(1370,#v[1,4,0,6,3,5,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 78) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 78 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent078
