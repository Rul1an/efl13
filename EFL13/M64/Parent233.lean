module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent233
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,2),(1,3),(2,12),(3,4),(4,21),(5,32),(6,8),(7,2),(8,16),(9,1),(10,8),(11,32),(12,48)]
private theorem fromParent : baseCells (EFL66.models 233) = concreteCells := by decide +kernel
private def links : List Link := [
(1107,#v[4,1,6,3,5,2,0]),
(1266,#v[4,2,6,3,1,5,0]),
(1242,#v[0,2,6,4,3,5,1]),
(1059,#v[1,0,6,4,3,5,2]),
(1289,#v[6,3,1,5,4,2,0]),
(1239,#v[4,3,1,2,6,5,0]),
(1366,#v[6,3,1,4,2,5,0]),
(1361,#v[1,3,2,4,6,5,0]),
(1266,#v[4,2,1,5,6,3,0]),
(1152,#v[3,1,6,5,4,2,0]),
(1152,#v[3,1,4,2,6,5,0]),
(1132,#v[6,3,4,1,5,2,0]),
(1239,#v[4,3,6,5,1,2,0]),
(1239,#v[1,2,6,5,4,3,0]),
(1289,#v[6,3,4,2,1,5,0]),
(1239,#v[1,2,4,3,6,5,0]),
(1107,#v[4,1,5,2,6,3,0]),
(1361,#v[1,3,6,5,2,4,0]),
(1242,#v[0,2,3,5,6,4,1]),
(1059,#v[6,4,3,5,1,0,2]),
(1321,#v[6,4,2,5,0,3,1]),
(1073,#v[6,3,0,4,1,5,2]),
(1266,#v[6,3,1,5,4,2,0]),
(1242,#v[6,4,0,2,3,5,1]),
(1360,#v[6,3,1,4,2,5,0]),
(1321,#v[6,4,0,3,2,5,1]),
(1107,#v[6,3,4,1,5,2,0]),
(1242,#v[6,4,3,5,0,2,1]),
(1266,#v[6,3,4,2,1,5,0]),
(1059,#v[6,4,1,0,3,5,2]),
(1242,#v[3,5,6,4,0,2,1]),
(1266,#v[1,5,6,3,4,2,0]),
(1360,#v[1,4,6,3,2,5,0]),
(1321,#v[0,3,6,4,2,5,1]),
(1239,#v[6,5,1,2,4,3,0]),
(1361,#v[6,5,2,4,1,3,0]),
(1366,#v[1,4,2,5,6,3,0]),
(1361,#v[6,5,1,3,2,4,0]),
(1361,#v[2,4,1,3,6,5,0]),
(1242,#v[3,5,0,2,6,4,1]),
(1403,#v[6,5,0,3,1,4,2]),
(1360,#v[1,4,2,5,6,3,0]),
(1152,#v[6,5,3,1,4,2,0]),
(1239,#v[6,5,4,3,1,2,0]),
(1289,#v[1,5,6,3,4,2,0]),
(1361,#v[2,4,6,5,1,3,0]),
(1366,#v[1,4,6,3,2,5,0]),
(1266,#v[1,5,4,2,6,3,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 233) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 233 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent233
