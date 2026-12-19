module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent062
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,6),(2,8),(3,2),(4,16),(5,3),(6,8),(7,4),(8,32),(9,0),(10,57),(11,16),(12,32)]
private theorem fromParent : baseCells (EFL66.models 62) = concreteCells := by decide +kernel
private def links : List Link := [
(680,#v[6,2,1,3,4,5,0]),
(645,#v[0,1,2,4,5,3,6]),
(645,#v[0,1,2,4,3,5,6]),
(1177,#v[0,1,2,5,3,4,6]),
(680,#v[6,2,1,4,3,5,0]),
(680,#v[6,2,1,4,5,3,0]),
(1069,#v[6,2,0,3,4,5,1]),
(645,#v[0,1,2,3,4,5,6]),
(1177,#v[0,1,2,3,5,4,6]),
(1177,#v[0,1,2,3,4,5,6]),
(605,#v[0,1,2,4,5,3,6]),
(605,#v[0,1,2,4,3,5,6]),
(1104,#v[0,1,2,5,3,4,6]),
(605,#v[0,1,2,3,4,5,6]),
(1104,#v[0,1,2,3,5,4,6]),
(1104,#v[0,1,2,3,4,5,6]),
(1097,#v[0,1,2,3,4,5,6]),
(702,#v[1,0,2,4,5,6,3]),
(868,#v[3,0,1,4,6,5,2]),
(702,#v[1,0,2,4,6,5,3]),
(1238,#v[1,0,2,4,6,5,3]),
(645,#v[0,2,1,4,5,3,6]),
(702,#v[1,2,0,4,5,6,3]),
(602,#v[0,1,2,6,4,5,3]),
(1088,#v[0,1,2,4,5,6,3]),
(680,#v[6,1,2,3,4,5,0]),
(645,#v[0,2,1,4,3,5,6]),
(1177,#v[0,2,1,5,3,4,6]),
(702,#v[1,2,0,4,6,5,3]),
(1238,#v[1,2,0,4,6,5,3]),
(1088,#v[0,1,2,4,6,5,3]),
(868,#v[3,0,1,6,4,5,2]),
(702,#v[1,0,2,6,4,5,3]),
(1238,#v[1,0,2,6,4,5,3]),
(868,#v[3,0,1,6,5,4,2]),
(1326,#v[2,0,1,6,4,5,3]),
(860,#v[2,0,1,6,4,5,3]),
(1238,#v[1,0,2,6,5,4,3]),
(1226,#v[1,0,2,6,4,5,3]),
(680,#v[6,1,2,4,3,5,0]),
(645,#v[0,2,1,3,4,5,6]),
(1177,#v[0,2,1,3,5,4,6]),
(702,#v[1,2,0,6,4,5,3]),
(1238,#v[1,2,0,6,4,5,3]),
(1088,#v[0,1,2,6,4,5,3]),
(680,#v[6,1,2,4,5,3,0]),
(1069,#v[6,0,2,3,4,5,1]),
(1177,#v[0,2,1,3,4,5,6]),
(1238,#v[1,2,0,6,5,4,3]),
(1226,#v[1,2,0,6,4,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 62) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 62 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent062
