module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent109
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,4),(1,8),(2,32),(3,4),(4,18),(5,16),(6,16),(7,32),(8,9),(9,3),(10,5),(11,8),(12,34)]
private theorem fromParent : baseCells (EFL66.models 109) = concreteCells := by decide +kernel
private def links : List Link := [
(1142,#v[4,6,1,2,5,3,0]),
(1113,#v[4,6,1,2,3,5,0]),
(1142,#v[4,6,1,2,3,5,0]),
(1378,#v[0,6,2,3,4,5,1]),
(1113,#v[4,6,1,2,5,3,0]),
(1397,#v[3,0,4,5,6,2,1]),
(1142,#v[6,4,3,5,1,2,0]),
(1397,#v[0,3,2,6,5,4,1]),
(1376,#v[6,0,4,5,3,2,1]),
(1396,#v[0,3,2,6,5,4,1]),
(1397,#v[0,3,2,6,4,5,1]),
(1376,#v[6,0,4,5,2,3,1]),
(1397,#v[3,0,4,5,2,6,1]),
(1396,#v[0,3,2,6,4,5,1]),
(1397,#v[3,0,5,4,6,2,1]),
(1142,#v[6,4,5,3,1,2,0]),
(1376,#v[6,0,5,4,3,2,1]),
(1397,#v[0,3,6,2,5,4,1]),
(1396,#v[0,3,6,2,5,4,1]),
(1376,#v[6,0,5,4,2,3,1]),
(1397,#v[0,3,6,2,4,5,1]),
(1397,#v[3,0,5,4,2,6,1]),
(1396,#v[0,3,6,2,4,5,1]),
(1396,#v[3,0,4,5,6,2,1]),
(1396,#v[3,0,5,4,6,2,1]),
(1113,#v[6,4,5,3,1,2,0]),
(1378,#v[6,0,4,5,2,3,1]),
(1113,#v[6,4,3,5,1,2,0]),
(1396,#v[3,0,4,5,2,6,1]),
(1396,#v[3,0,5,4,2,6,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 109) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 109 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent109
