module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent004
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,20),(2,5),(3,6),(4,16),(5,32),(6,3),(7,24),(8,32),(9,0),(10,9),(11,32),(12,0)]
private theorem fromParent : baseCells (EFL66.models 4) = concreteCells := by decide +kernel
private def links : List Link := [
(342,#v[0,1,2,3,4,5,6]),
(886,#v[0,1,2,3,4,5,6]),
(450,#v[0,1,3,2,4,5,6]),
(445,#v[0,1,3,2,4,5,6]),
(944,#v[0,1,3,2,4,5,6]),
(357,#v[0,1,2,3,4,5,6]),
(889,#v[0,1,2,3,4,5,6]),
(882,#v[0,1,2,3,4,5,6]),
(1356,#v[0,1,2,3,4,5,6]),
(545,#v[0,1,3,2,4,5,6]),
(869,#v[0,1,3,2,4,5,6]),
(342,#v[1,0,2,3,4,5,6]),
(1028,#v[0,1,3,2,4,5,6]),
(886,#v[1,0,2,3,4,5,6]),
(1350,#v[0,1,2,3,6,5,4]),
(357,#v[1,0,3,2,4,5,6]),
(889,#v[1,0,3,2,4,5,6]),
(342,#v[1,0,3,2,4,5,6]),
(882,#v[1,0,3,2,4,5,6]),
(886,#v[1,0,3,2,4,5,6]),
(1356,#v[1,0,3,2,4,5,6]),
(357,#v[0,1,3,2,4,5,6]),
(889,#v[0,1,3,2,4,5,6]),
(450,#v[0,1,2,3,4,5,6]),
(342,#v[0,1,3,2,4,5,6]),
(882,#v[0,1,3,2,4,5,6]),
(445,#v[0,1,2,3,4,5,6]),
(886,#v[0,1,3,2,4,5,6]),
(944,#v[0,1,2,3,4,5,6]),
(1356,#v[0,1,3,2,4,5,6]),
(559,#v[0,1,2,3,4,5,6]),
(874,#v[0,1,2,3,4,5,6]),
(357,#v[1,0,2,3,4,5,6]),
(1034,#v[0,1,2,3,4,5,6]),
(889,#v[1,0,2,3,4,5,6]),
(1346,#v[0,1,2,3,6,4,5]),
(545,#v[0,1,2,3,4,5,6]),
(1027,#v[0,1,2,3,4,5,6]),
(869,#v[0,1,2,3,4,5,6]),
(882,#v[1,0,2,3,4,5,6]),
(1352,#v[0,1,2,3,4,6,5]),
(1028,#v[0,1,2,3,4,5,6]),
(1418,#v[0,1,2,3,4,5,6]),
(1350,#v[0,1,3,2,6,5,4]),
(1356,#v[1,0,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 4) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 4 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent004
