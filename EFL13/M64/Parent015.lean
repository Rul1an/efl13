module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent015
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,6),(1,8),(2,16),(3,18),(4,32),(5,32),(6,4),(7,8),(8,9),(9,16),(10,3),(11,32),(12,5)]
private theorem fromParent : baseCells (EFL66.models 15) = concreteCells := by decide +kernel
private def links : List Link := [
(1283,#v[0,1,2,3,4,5,6]),
(1270,#v[0,1,2,3,4,5,6]),
(1258,#v[0,1,2,3,4,5,6]),
(1265,#v[0,1,2,3,4,5,6]),
(1261,#v[0,1,2,3,4,5,6]),
(1236,#v[0,1,2,3,4,5,6]),
(1338,#v[0,1,2,3,4,5,6]),
(1386,#v[6,0,3,4,2,5,1]),
(1283,#v[1,0,2,4,3,5,6]),
(1224,#v[1,0,2,4,3,5,6]),
(1356,#v[2,1,0,4,6,5,3]),
(1265,#v[1,0,2,4,3,5,6]),
(1324,#v[1,0,2,4,3,5,6]),
(1376,#v[1,6,4,2,5,3,0]),
(1258,#v[1,0,2,4,3,5,6]),
(1394,#v[0,6,3,2,5,4,1]),
(1324,#v[0,1,2,3,4,5,6]),
(1224,#v[0,1,2,3,4,5,6]),
(1376,#v[6,1,4,5,2,3,0]),
(1270,#v[1,0,2,4,3,5,6]),
(1356,#v[1,2,0,6,4,5,3]),
(1394,#v[6,0,3,5,2,4,1]),
(1354,#v[2,1,0,4,6,5,3]),
(1223,#v[0,1,2,3,4,5,6]),
(1261,#v[1,0,2,4,3,5,6]),
(1355,#v[1,2,0,6,4,5,3]),
(1354,#v[1,2,0,6,4,5,3]),
(1403,#v[6,0,2,5,3,4,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 15) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 15 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent015
