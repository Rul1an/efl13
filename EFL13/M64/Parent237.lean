module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent237
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,3),(1,8),(2,32),(3,22),(4,16),(5,16),(6,8),(7,32),(8,2),(9,13),(10,4),(11,1),(12,32)]
private theorem fromParent : baseCells (EFL66.models 237) = concreteCells := by decide +kernel
private def links : List Link := [
(1196,#v[6,2,4,1,5,3,0]),
(1166,#v[6,3,4,1,2,5,0]),
(1300,#v[6,3,1,2,4,5,0]),
(1196,#v[2,6,4,5,1,3,0]),
(1321,#v[6,2,1,4,5,3,0]),
(1300,#v[3,6,1,4,2,5,0]),
(1071,#v[1,3,6,0,5,4,2]),
(1095,#v[4,5,6,1,2,3,0]),
(1257,#v[4,1,6,2,5,3,0]),
(1255,#v[6,5,1,2,4,3,0]),
(1309,#v[0,3,6,2,5,4,1]),
(1312,#v[0,3,6,2,4,5,1]),
(1281,#v[4,1,6,3,2,5,0]),
(1291,#v[6,4,1,2,3,5,0]),
(1281,#v[1,4,6,2,3,5,0]),
(1371,#v[4,1,2,3,6,5,0]),
(1332,#v[1,2,6,3,4,5,0]),
(1218,#v[0,3,6,1,4,5,2]),
(1260,#v[0,2,6,3,5,4,1]),
(1309,#v[3,0,6,5,2,4,1]),
(1071,#v[3,1,6,5,0,4,2]),
(1255,#v[5,6,1,4,2,3,0]),
(1257,#v[1,4,6,5,2,3,0]),
(1260,#v[2,0,6,5,3,4,1]),
(1374,#v[3,0,2,5,6,4,1]),
(1323,#v[1,2,6,4,5,3,0]),
(1374,#v[0,3,2,6,5,4,1]),
(1312,#v[3,0,6,4,2,5,1]),
(1218,#v[3,0,6,4,1,5,2]),
(1332,#v[2,1,6,4,3,5,0]),
(1371,#v[1,4,2,6,3,5,0]),
(1355,#v[1,2,3,6,4,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 237) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 237 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent237
