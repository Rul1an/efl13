module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent157
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,8),(1,10),(2,32),(3,1),(4,32),(5,16),(6,38),(7,8),(8,0),(9,5),(10,3),(11,16),(12,20)]
private theorem fromParent : baseCells (EFL66.models 157) = concreteCells := by decide +kernel
private def links : List Link := [
(933,#v[0,1,2,4,5,6,3]),
(963,#v[2,0,1,3,4,6,5]),
(1381,#v[2,0,1,3,4,6,5]),
(632,#v[2,0,6,1,5,3,4]),
(972,#v[6,1,4,2,5,3,0]),
(971,#v[2,0,1,3,5,6,4]),
(935,#v[0,1,2,4,5,6,3]),
(932,#v[0,1,3,4,5,6,2]),
(1370,#v[0,1,2,4,5,6,3]),
(934,#v[0,3,2,4,6,5,1]),
(643,#v[1,0,3,2,5,6,4]),
(1389,#v[2,0,1,3,4,6,5]),
(971,#v[6,4,1,3,2,5,0]),
(971,#v[6,1,4,2,3,5,0]),
(1174,#v[1,0,3,2,5,6,4]),
(1106,#v[2,0,6,1,5,3,4]),
(1193,#v[6,0,3,1,4,5,2]),
(1390,#v[2,0,1,3,5,6,4]),
(984,#v[6,0,3,2,5,4,1]),
(937,#v[0,2,3,6,5,4,1]),
(971,#v[2,1,0,5,3,6,4]),
(1375,#v[2,1,0,4,3,6,5]),
(593,#v[0,1,6,4,5,3,2]),
(984,#v[2,0,1,4,5,6,3]),
(934,#v[0,2,3,6,4,5,1]),
(1367,#v[0,2,1,5,4,6,3]),
(931,#v[0,1,3,6,5,4,2]),
(1390,#v[2,1,0,5,3,6,4]),
(984,#v[6,3,0,5,2,4,1]),
(1080,#v[0,1,2,3,4,5,6]),
(1393,#v[2,0,1,4,5,6,3]),
(933,#v[0,2,1,5,4,6,3]),
(1366,#v[0,1,2,4,5,6,3]),
(937,#v[0,3,2,5,6,4,1]),
(1381,#v[2,1,0,4,3,6,5]),
(972,#v[6,4,1,5,2,3,0]),
(632,#v[2,6,0,5,1,3,4]),
(1195,#v[1,0,6,3,5,2,4]),
(1195,#v[1,6,0,5,3,2,4]),
(1375,#v[2,0,1,3,4,6,5]),
(593,#v[0,6,1,5,4,3,2]),
(932,#v[0,3,1,5,4,6,2]),
(1370,#v[0,2,1,5,4,6,3]),
(1365,#v[0,1,2,4,5,6,3]),
(1367,#v[0,1,2,4,5,6,3]),
(1174,#v[1,3,0,5,2,6,4]),
(1193,#v[6,3,0,4,1,5,2]),
(1106,#v[2,6,0,5,1,3,4]),
(1080,#v[0,2,1,4,3,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 157) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 157 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent157
