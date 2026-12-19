module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent209
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,2),(1,4),(2,32),(3,41),(4,32),(5,8),(6,5),(7,24),(8,16),(9,16),(10,4),(11,3),(12,2)]
private theorem fromParent : baseCells (EFL66.models 209) = concreteCells := by decide +kernel
private def links : List Link := [
(1141,#v[4,1,2,6,5,3,0]),
(1077,#v[1,0,3,6,5,4,2]),
(1113,#v[0,1,2,6,5,3,4]),
(1112,#v[0,1,2,6,5,3,4]),
(1143,#v[4,1,2,5,3,6,0]),
(1270,#v[6,3,5,1,4,2,0]),
(1392,#v[1,2,6,4,5,3,0]),
(1114,#v[4,1,5,6,3,2,0]),
(1130,#v[6,3,5,4,1,2,0]),
(1174,#v[3,1,5,4,2,6,0]),
(1396,#v[1,2,6,3,4,5,0]),
(1224,#v[6,4,5,0,2,3,1]),
(1393,#v[0,2,6,3,5,4,1]),
(1390,#v[1,2,6,4,3,5,0]),
(1270,#v[6,5,3,1,4,2,0]),
(1114,#v[4,5,1,6,3,2,0]),
(1130,#v[6,5,3,4,1,2,0]),
(1392,#v[1,6,2,4,5,3,0]),
(1174,#v[3,5,1,4,2,6,0]),
(1224,#v[6,5,4,0,2,3,1]),
(1396,#v[1,6,2,3,4,5,0]),
(1393,#v[0,6,2,3,5,4,1]),
(1390,#v[1,6,2,4,3,5,0]),
(1261,#v[6,5,3,1,4,2,0]),
(1230,#v[6,4,5,1,2,3,0]),
(1261,#v[6,3,5,1,4,2,0]),
(1080,#v[2,4,5,6,3,0,1]),
(1106,#v[6,5,3,4,1,2,0]),
(1080,#v[2,5,4,6,3,0,1]),
(1106,#v[6,3,5,4,1,2,0]),
(1223,#v[6,5,4,0,2,3,1]),
(1223,#v[6,4,5,0,2,3,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 209) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 209 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent209
