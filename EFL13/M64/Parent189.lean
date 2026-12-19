module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent189
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,8),(2,10),(3,0),(4,32),(5,16),(6,4),(7,3),(8,8),(9,32),(10,1),(11,16),(12,54)]
private theorem fromParent : baseCells (EFL66.models 189) = concreteCells := by decide +kernel
private def links : List Link := [
(1149,#v[2,0,6,1,4,5,3]),
(658,#v[2,4,6,1,5,3,0]),
(658,#v[2,4,6,1,3,5,0]),
(1075,#v[0,1,2,3,4,5,6]),
(600,#v[0,2,6,4,5,3,1]),
(600,#v[0,2,6,4,3,5,1]),
(1071,#v[0,2,6,4,5,3,1]),
(1071,#v[0,2,6,4,3,5,1]),
(677,#v[1,4,6,5,2,3,0]),
(1153,#v[2,0,4,1,6,5,3]),
(1153,#v[2,0,4,1,5,6,3]),
(1079,#v[0,1,2,3,6,5,4]),
(1177,#v[6,0,5,1,3,4,2]),
(1276,#v[0,1,3,4,6,5,2]),
(1151,#v[1,0,3,2,6,5,4]),
(613,#v[5,4,6,1,2,3,0]),
(670,#v[5,4,2,1,6,3,0]),
(956,#v[6,1,5,2,4,3,0]),
(906,#v[0,2,3,4,6,5,1]),
(670,#v[5,4,2,1,3,6,0]),
(956,#v[6,1,5,2,3,4,0]),
(906,#v[0,2,3,4,5,6,1]),
(801,#v[2,6,1,3,4,5,0]),
(879,#v[0,3,2,4,6,5,1]),
(903,#v[0,1,3,4,6,5,2]),
(1205,#v[1,0,3,6,5,4,2]),
(1205,#v[1,0,3,6,4,5,2]),
(1078,#v[0,2,1,6,4,5,3]),
(1275,#v[0,1,3,6,4,5,2]),
(991,#v[4,1,5,6,2,3,0]),
(954,#v[4,2,1,6,5,3,0]),
(912,#v[0,2,3,6,5,4,1]),
(954,#v[4,2,1,6,3,5,0]),
(912,#v[0,2,3,6,4,5,1]),
(878,#v[0,3,2,6,4,5,1]),
(1074,#v[0,1,2,3,6,4,5]),
(1174,#v[1,3,0,5,6,4,2]),
(1063,#v[0,6,2,5,4,3,1]),
(1210,#v[0,2,3,5,6,4,1]),
(1174,#v[1,3,0,5,4,6,2]),
(1063,#v[0,6,2,5,3,4,1]),
(1210,#v[0,2,3,5,4,6,1]),
(1101,#v[1,6,0,5,3,4,2]),
(1248,#v[0,3,1,4,6,5,2]),
(1267,#v[0,1,2,4,6,5,3]),
(728,#v[4,6,1,5,2,3,0]),
(674,#v[1,6,4,5,2,3,0]),
(725,#v[1,6,4,5,2,3,0]),
(803,#v[2,6,1,5,4,3,0]),
(881,#v[0,3,2,5,6,4,1]),
(803,#v[2,6,1,5,3,4,0]),
(881,#v[0,3,2,5,4,6,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 189) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 189 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent189
