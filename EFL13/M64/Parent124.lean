module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent124
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,8),(2,2),(3,8),(4,4),(5,9),(6,16),(7,16),(8,22),(9,3),(10,32),(11,32),(12,32)]
private theorem fromParent : baseCells (EFL66.models 124) = concreteCells := by decide +kernel
private def links : List Link := [
(1405,#v[0,2,6,3,4,5,1]),
(1385,#v[0,3,6,2,4,5,1]),
(1380,#v[0,3,6,2,5,4,1]),
(1372,#v[2,0,6,4,3,5,1]),
(1360,#v[1,0,6,4,3,5,2]),
(1398,#v[0,2,6,3,4,5,1]),
(1418,#v[2,0,1,4,6,5,3]),
(1295,#v[4,1,6,3,2,5,0]),
(1320,#v[1,0,2,4,6,5,3]),
(1295,#v[4,6,1,3,2,5,0]),
(1405,#v[0,6,2,3,4,5,1]),
(1320,#v[1,2,0,4,6,5,3]),
(1385,#v[0,6,3,2,4,5,1]),
(1148,#v[0,1,2,3,6,5,4]),
(1145,#v[0,2,3,1,6,5,4]),
(1380,#v[0,6,3,2,5,4,1]),
(1417,#v[0,2,3,6,4,5,1]),
(1415,#v[2,0,1,4,6,5,3]),
(1416,#v[2,0,1,4,6,5,3]),
(1413,#v[0,2,3,6,4,5,1]),
(1410,#v[0,2,3,6,5,4,1]),
(1319,#v[3,0,6,5,2,4,1]),
(1413,#v[0,3,2,6,4,5,1]),
(1410,#v[0,3,2,6,5,4,1]),
(1372,#v[2,6,0,4,3,5,1]),
(1319,#v[3,6,0,5,2,4,1]),
(1360,#v[1,6,0,4,3,5,2]),
(1176,#v[0,1,2,5,6,4,3]),
(1399,#v[0,2,3,6,5,4,1]),
(1398,#v[0,6,2,3,4,5,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 124) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 124 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent124
