module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent013
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,9),(1,10),(2,6),(3,3),(4,32),(5,0),(6,5),(7,8),(8,16),(9,16),(10,52),(11,32),(12,0)]
private theorem fromParent : baseCells (EFL66.models 13) = concreteCells := by decide +kernel
private def links : List Link := [
(390,#v[0,1,2,3,4,5,6]),
(921,#v[0,1,2,3,4,5,6]),
(390,#v[0,1,2,3,5,4,6]),
(836,#v[1,0,2,3,4,5,6]),
(313,#v[1,0,2,3,4,5,6]),
(836,#v[1,0,2,3,5,4,6]),
(833,#v[1,0,2,3,4,5,6]),
(1333,#v[1,0,2,3,4,5,6]),
(836,#v[0,1,2,3,4,5,6]),
(390,#v[1,0,2,3,4,5,6]),
(313,#v[0,1,2,3,4,5,6]),
(921,#v[1,0,2,3,4,5,6]),
(836,#v[0,1,2,3,5,4,6]),
(833,#v[0,1,2,3,4,5,6]),
(1333,#v[0,1,2,3,4,5,6]),
(390,#v[1,0,2,3,5,4,6]),
(896,#v[0,1,2,3,4,5,6]),
(412,#v[3,1,6,0,5,4,2]),
(364,#v[0,1,2,3,4,5,6]),
(782,#v[3,1,6,0,4,5,2]),
(896,#v[0,1,2,3,5,4,6]),
(1362,#v[0,1,2,3,4,5,6]),
(412,#v[3,1,6,0,4,5,2]),
(994,#v[0,1,2,3,4,5,6]),
(541,#v[0,1,2,3,4,5,6]),
(513,#v[0,1,2,3,4,5,6]),
(1025,#v[0,1,2,3,4,5,6]),
(994,#v[0,1,2,3,5,4,6]),
(992,#v[0,1,2,3,4,5,6]),
(1406,#v[0,1,2,3,4,5,6]),
(541,#v[0,1,2,3,5,4,6]),
(537,#v[0,1,2,3,4,5,6]),
(896,#v[1,0,2,3,4,5,6]),
(866,#v[0,1,2,3,4,6,5]),
(831,#v[0,1,2,3,6,4,5]),
(1327,#v[0,1,2,3,4,6,5]),
(412,#v[1,3,6,0,5,4,2]),
(364,#v[1,0,2,3,4,5,6]),
(327,#v[0,1,2,3,6,4,5]),
(782,#v[1,3,6,0,4,5,2]),
(896,#v[1,0,2,3,5,4,6]),
(1362,#v[1,0,2,3,4,5,6]),
(866,#v[0,1,2,3,6,4,5]),
(868,#v[0,1,3,2,6,5,4]),
(1347,#v[0,1,3,2,6,5,4]),
(1327,#v[0,1,2,3,6,4,5]),
(1326,#v[0,1,2,3,6,4,5]),
(412,#v[1,3,6,0,4,5,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 13) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 13 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent013
