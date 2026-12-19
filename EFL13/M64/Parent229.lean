module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent229
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,3),(1,8),(2,12),(3,16),(4,16),(5,21),(6,2),(7,0),(8,8),(9,1),(10,32),(11,32),(12,38)]
private theorem fromParent : baseCells (EFL66.models 229) = concreteCells := by decide +kernel
private def links : List Link := [
(633,#v[6,3,4,1,2,5,0]),
(1059,#v[6,3,2,0,4,5,1]),
(633,#v[3,6,4,1,5,2,0]),
(597,#v[6,3,2,4,0,5,1]),
(1073,#v[6,0,2,5,3,4,1]),
(597,#v[3,6,2,4,5,0,1]),
(1060,#v[6,3,2,4,0,5,1]),
(636,#v[6,3,4,5,1,2,0]),
(1060,#v[3,6,2,4,5,0,1]),
(715,#v[2,0,6,5,4,3,1]),
(1204,#v[6,5,0,1,2,4,3]),
(806,#v[0,3,6,4,2,5,1]),
(614,#v[6,5,4,1,2,3,0]),
(591,#v[6,5,2,0,3,4,1]),
(954,#v[3,0,2,4,5,6,1]),
(1205,#v[4,2,0,1,5,6,3]),
(591,#v[5,6,2,0,4,3,1]),
(1400,#v[3,0,1,4,5,6,2]),
(891,#v[0,2,3,4,6,5,1]),
(806,#v[3,0,6,4,5,2,1]),
(1400,#v[0,3,1,4,6,5,2]),
(1204,#v[5,6,0,1,4,2,3]),
(1205,#v[2,4,0,1,6,5,3]),
(715,#v[0,2,6,5,3,4,1]),
(954,#v[0,3,2,4,6,5,1]),
(714,#v[2,0,6,5,4,3,1]),
(1062,#v[0,2,6,5,1,4,3]),
(802,#v[0,3,6,4,2,5,1]),
(604,#v[4,5,6,3,1,2,0]),
(1102,#v[1,0,6,5,4,3,2]),
(830,#v[0,1,6,5,3,4,2]),
(802,#v[3,0,6,4,5,2,1]),
(1102,#v[0,1,6,5,3,4,2]),
(1062,#v[2,0,6,5,4,1,3]),
(714,#v[0,2,6,5,3,4,1]),
(1106,#v[2,0,6,5,4,3,1]),
(835,#v[1,2,6,5,3,4,0]),
(727,#v[4,1,6,5,3,2,0]),
(1181,#v[0,3,6,5,2,4,1]),
(1044,#v[3,4,6,5,1,2,0]),
(1063,#v[0,2,6,5,1,4,3]),
(727,#v[1,4,6,5,2,3,0]),
(803,#v[0,3,6,5,2,4,1]),
(1399,#v[2,0,1,4,5,6,3]),
(803,#v[3,0,6,5,4,2,1]),
(1063,#v[2,0,6,5,4,1,3]),
(1223,#v[0,1,6,5,3,4,2]),
(1181,#v[3,0,6,5,4,2,1]),
(835,#v[2,1,6,5,4,3,0]),
(1106,#v[0,2,6,5,3,4,1]),
(1399,#v[0,2,1,4,6,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 229) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 229 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent229
