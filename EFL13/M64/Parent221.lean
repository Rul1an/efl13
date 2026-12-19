module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent221
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,3),(1,4),(2,32),(3,8),(4,16),(5,2),(6,32),(7,16),(8,4),(9,8),(10,58),(11,5),(12,1)]
private theorem fromParent : baseCells (EFL66.models 221) = concreteCells := by decide +kernel
private def links : List Link := [
(1179,#v[2,6,1,4,5,3,0]),
(1179,#v[2,6,1,3,4,5,0]),
(1179,#v[2,6,1,4,3,5,0]),
(1213,#v[1,6,4,2,5,3,0]),
(1213,#v[1,6,4,5,2,3,0]),
(1213,#v[1,6,4,2,3,5,0]),
(1127,#v[4,6,1,2,5,3,0]),
(1127,#v[4,6,1,5,2,3,0]),
(1276,#v[4,1,2,6,5,3,0]),
(1233,#v[0,3,2,6,5,4,1]),
(1127,#v[4,6,1,2,3,5,0]),
(1276,#v[4,1,2,3,6,5,0]),
(1233,#v[0,3,2,4,6,5,1]),
(1276,#v[4,1,2,6,3,5,0]),
(1233,#v[0,3,2,6,4,5,1]),
(1326,#v[0,2,3,6,4,5,1]),
(1226,#v[0,3,2,6,4,5,1]),
(1123,#v[5,6,4,1,2,3,0]),
(1286,#v[4,1,5,2,6,3,0]),
(1215,#v[1,4,6,2,5,3,0]),
(1284,#v[1,4,5,2,6,3,0]),
(1286,#v[4,1,5,6,2,3,0]),
(1215,#v[1,4,6,5,2,3,0]),
(1284,#v[1,4,5,6,2,3,0]),
(1315,#v[2,1,6,4,5,3,0]),
(1330,#v[1,2,4,6,5,3,0]),
(1286,#v[4,1,5,2,3,6,0]),
(1215,#v[1,4,6,2,3,5,0]),
(1284,#v[1,4,5,2,3,6,0]),
(1315,#v[2,1,6,3,4,5,0]),
(1330,#v[1,2,4,3,6,5,0]),
(1315,#v[2,1,6,4,3,5,0]),
(1330,#v[1,2,4,6,3,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 221) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 221 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent221
