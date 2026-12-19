module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent246
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,4),(1,7),(2,16),(3,1),(4,42),(5,25),(6,0),(7,4),(8,32),(9,2),(10,16),(11,8),(12,32)]
private theorem fromParent : baseCells (EFL66.models 246) = concreteCells := by decide +kernel
private def links : List Link := [
(742,#v[1,6,2,4,3,5,0]),
(628,#v[6,3,1,4,2,5,0]),
(1048,#v[6,3,1,4,2,5,0]),
(609,#v[6,4,1,5,2,3,0]),
(745,#v[6,1,2,4,3,5,0]),
(745,#v[6,4,3,1,2,5,0]),
(762,#v[1,6,2,3,5,4,0]),
(1189,#v[0,6,2,3,5,4,1]),
(745,#v[1,6,2,4,5,3,0]),
(683,#v[6,0,1,3,4,5,2]),
(783,#v[1,6,2,3,5,4,0]),
(1055,#v[6,2,0,3,4,5,1]),
(1055,#v[2,6,0,3,5,4,1]),
(628,#v[3,6,1,4,5,2,0]),
(762,#v[6,1,2,3,4,5,0]),
(1048,#v[3,6,1,4,5,2,0]),
(1189,#v[6,0,2,3,4,5,1]),
(1059,#v[6,3,1,2,4,5,0]),
(742,#v[6,1,2,4,5,3,0]),
(745,#v[4,6,3,1,5,2,0]),
(783,#v[6,1,2,3,4,5,0]),
(1055,#v[2,3,5,6,0,4,1]),
(628,#v[3,4,5,6,1,2,0]),
(762,#v[6,3,4,1,2,5,0]),
(1055,#v[3,2,5,6,4,0,1]),
(1083,#v[6,3,5,0,2,4,1]),
(762,#v[3,6,4,1,5,2,0]),
(762,#v[1,3,5,6,2,4,0]),
(1189,#v[0,3,5,6,2,4,1]),
(745,#v[1,4,5,6,2,3,0]),
(783,#v[1,3,5,6,2,4,0]),
(683,#v[6,3,4,0,1,5,2]),
(1055,#v[6,3,4,2,0,5,1]),
(1048,#v[3,4,5,6,1,2,0]),
(1059,#v[6,2,4,3,1,5,0]),
(1189,#v[6,3,4,0,2,5,1]),
(745,#v[4,1,5,6,3,2,0]),
(742,#v[6,4,5,1,2,3,0]),
(783,#v[6,3,4,1,2,5,0]),
(1083,#v[0,6,2,3,4,5,1]),
(1059,#v[2,6,4,3,5,1,0]),
(1393,#v[0,1,6,3,4,5,2]),
(1393,#v[0,3,4,1,6,5,2]),
(783,#v[3,1,5,6,4,2,0]),
(783,#v[3,6,4,1,5,2,0]),
(931,#v[1,2,6,3,4,5,0]),
(1055,#v[3,6,4,2,5,0,1]),
(1083,#v[6,0,2,3,5,4,1]),
(762,#v[3,1,5,6,4,2,0]),
(1189,#v[3,0,5,6,4,2,1]),
(1189,#v[3,6,4,0,5,2,1]),
(1393,#v[3,0,4,1,5,6,2]),
(683,#v[3,6,4,0,5,1,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 246) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 246 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent246
