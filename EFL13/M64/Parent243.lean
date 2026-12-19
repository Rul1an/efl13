module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent243
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,2),(1,3),(2,32),(3,8),(4,16),(5,16),(6,52),(7,2),(8,4),(9,8),(10,13),(11,32),(12,1)]
private theorem fromParent : baseCells (EFL66.models 243) = concreteCells := by decide +kernel
private def links : List Link := [
(1128,#v[4,1,6,2,5,3,0]),
(1135,#v[4,3,6,5,1,2,0]),
(1290,#v[4,3,1,5,6,2,0]),
(1150,#v[3,1,6,5,4,2,0]),
(1228,#v[1,2,6,4,5,3,0]),
(1128,#v[4,1,6,2,3,5,0]),
(1149,#v[3,1,6,2,4,5,0]),
(1274,#v[6,3,1,2,4,5,0]),
(1227,#v[1,2,6,3,4,5,0]),
(1290,#v[4,3,1,5,2,6,0]),
(1150,#v[3,1,6,5,2,4,0]),
(1228,#v[1,2,6,4,3,5,0]),
(1222,#v[0,2,6,3,4,5,1]),
(1362,#v[1,3,2,6,4,5,0]),
(1111,#v[6,3,4,1,5,2,0]),
(1157,#v[3,5,6,4,1,2,0]),
(1299,#v[3,4,1,5,6,2,0]),
(1111,#v[6,3,4,1,2,5,0]),
(1075,#v[6,3,2,0,4,5,1]),
(1262,#v[6,3,1,2,4,5,0]),
(1299,#v[3,4,1,5,2,6,0]),
(1138,#v[4,5,6,3,1,2,0]),
(1272,#v[6,5,1,2,4,3,0]),
(1268,#v[1,4,6,2,5,3,0]),
(1070,#v[3,4,6,5,0,1,2]),
(1154,#v[3,4,6,5,1,2,0]),
(1168,#v[3,4,6,5,1,2,0]),
(1367,#v[1,4,2,6,5,3,0]),
(1272,#v[6,5,1,2,3,4,0]),
(1268,#v[1,4,6,2,3,5,0]),
(1307,#v[0,3,6,2,4,5,1]),
(1217,#v[0,3,6,1,4,5,2]),
(1367,#v[1,4,2,6,3,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 243) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 243 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent243
