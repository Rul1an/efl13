module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent170
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,8),(2,16),(3,8),(4,32),(5,10),(6,32),(7,3),(8,32),(9,22),(10,1),(11,4),(12,16)]
private theorem fromParent : baseCells (EFL66.models 170) = concreteCells := by decide +kernel
private def links : List Link := [
(1167,#v[2,0,6,1,3,5,4]),
(1114,#v[2,0,6,1,3,5,4]),
(1198,#v[1,0,6,3,2,5,4]),
(1081,#v[0,1,6,4,3,5,2]),
(1080,#v[0,1,6,5,3,4,2]),
(1187,#v[1,0,2,3,6,5,4]),
(1391,#v[6,1,4,2,3,5,0]),
(1305,#v[0,1,2,4,6,5,3]),
(1283,#v[4,6,1,3,2,5,0]),
(1375,#v[6,1,5,2,4,3,0]),
(1174,#v[2,0,4,1,6,5,3]),
(1306,#v[0,1,2,4,6,5,3]),
(1397,#v[2,1,0,4,6,5,3]),
(1265,#v[2,6,0,4,3,5,1]),
(1368,#v[0,1,3,4,6,5,2]),
(1356,#v[0,3,1,4,6,5,2]),
(1193,#v[1,0,2,5,6,4,3]),
(1195,#v[2,6,4,5,1,3,0]),
(1304,#v[0,1,2,4,6,5,3]),
(1258,#v[4,6,1,5,2,3,0]),
(1371,#v[0,2,3,6,4,5,1]),
(1265,#v[4,6,1,3,2,5,0]),
(1296,#v[2,6,0,5,3,4,1]),
(1302,#v[3,6,1,5,2,4,0]),
(1367,#v[0,2,3,6,5,4,1]),
(1396,#v[2,1,0,5,6,4,3]),
(1261,#v[2,6,0,5,3,4,1]),
(1365,#v[0,1,3,4,6,5,2]),
(1354,#v[0,3,1,5,6,4,2]),
(1355,#v[0,3,2,6,4,5,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 170) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 170 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent170
