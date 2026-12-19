module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent205
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,8),(2,16),(3,0),(4,4),(5,1),(6,32),(7,16),(8,14),(9,32),(10,3),(11,8),(12,50)]
private theorem fromParent : baseCells (EFL66.models 205) = concreteCells := by decide +kernel
private def links : List Link := [
(660,#v[2,4,6,1,3,5,0]),
(1206,#v[1,0,6,2,4,5,3]),
(660,#v[2,4,6,1,5,3,0]),
(594,#v[0,1,6,3,4,5,2]),
(1072,#v[0,2,6,4,3,5,1]),
(615,#v[5,6,3,4,1,2,0]),
(1072,#v[0,2,6,4,5,3,1]),
(1075,#v[0,1,6,3,4,5,2]),
(1190,#v[1,0,2,6,3,5,4]),
(726,#v[4,6,1,2,3,5,0]),
(791,#v[0,1,2,6,4,5,3]),
(608,#v[5,6,4,3,1,2,0]),
(655,#v[2,6,4,1,3,5,0]),
(1180,#v[3,6,0,2,4,5,1]),
(1274,#v[0,1,2,6,4,5,3]),
(1190,#v[1,0,2,6,5,3,4]),
(1053,#v[0,6,1,3,4,5,2]),
(1177,#v[1,0,2,6,3,4,5]),
(782,#v[3,6,1,2,4,5,0]),
(726,#v[4,6,1,2,5,3,0]),
(757,#v[2,6,0,3,4,5,1]),
(801,#v[3,6,0,2,4,5,1]),
(791,#v[0,1,2,6,5,4,3]),
(784,#v[0,1,2,6,4,5,3]),
(655,#v[2,6,4,1,5,3,0]),
(1390,#v[2,1,0,6,4,5,3]),
(1290,#v[0,1,2,6,4,5,3]),
(1042,#v[5,6,3,4,1,2,0]),
(1205,#v[1,0,3,5,2,6,4]),
(1062,#v[0,6,2,4,3,5,1]),
(884,#v[0,3,1,6,4,5,2]),
(637,#v[5,6,3,4,1,2,0]),
(802,#v[2,6,1,4,3,5,0]),
(792,#v[0,1,2,6,4,5,3]),
(911,#v[0,2,3,6,4,5,1]),
(621,#v[4,6,3,5,1,2,0]),
(620,#v[3,6,4,5,1,2,0]),
(1362,#v[0,2,1,6,4,5,3]),
(1390,#v[2,1,0,6,5,4,3]),
(1100,#v[1,6,0,3,4,5,2]),
(1383,#v[2,1,0,6,4,5,3]),
(1290,#v[0,1,2,6,5,4,3]),
(1273,#v[0,1,2,6,4,5,3]),
(1275,#v[0,1,2,6,4,5,3]),
(1205,#v[1,0,3,5,6,2,4]),
(1062,#v[0,6,2,4,5,3,1]),
(884,#v[0,3,1,6,5,4,2]),
(878,#v[0,3,1,6,4,5,2]),
(802,#v[2,6,1,4,5,3,0]),
(911,#v[0,2,3,6,5,4,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 205) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 205 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent205
