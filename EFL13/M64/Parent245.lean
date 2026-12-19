module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent245
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,2),(1,3),(2,32),(3,4),(4,16),(5,1),(6,4),(7,2),(8,32),(9,61),(10,8),(11,8),(12,16)]
private theorem fromParent : baseCells (EFL66.models 245) = concreteCells := by decide +kernel
private def links : List Link := [
(1126,#v[4,1,2,6,5,3,0]),
(1126,#v[4,1,6,5,2,3,0]),
(1226,#v[1,2,6,4,5,3,0]),
(1126,#v[4,1,6,2,5,3,0]),
(1126,#v[4,1,2,6,3,5,0]),
(1226,#v[1,2,3,6,4,5,0]),
(1126,#v[4,1,2,3,6,5,0]),
(1226,#v[1,2,6,4,3,5,0]),
(1126,#v[4,1,6,2,3,5,0]),
(1226,#v[1,2,6,3,4,5,0]),
(1098,#v[6,3,1,4,5,2,0]),
(1098,#v[6,3,4,5,1,2,0]),
(1098,#v[6,3,4,1,5,2,0]),
(1098,#v[6,3,1,4,2,5,0]),
(1098,#v[6,3,1,2,4,5,0]),
(1098,#v[6,3,4,1,2,5,0]),
(1119,#v[6,5,1,4,2,3,0]),
(1267,#v[1,4,2,6,5,3,0]),
(1119,#v[6,5,1,2,4,3,0]),
(1267,#v[1,4,6,5,2,3,0]),
(1119,#v[6,5,4,1,2,3,0]),
(1267,#v[1,4,6,2,5,3,0]),
(1267,#v[1,4,2,6,3,5,0]),
(1119,#v[6,5,1,2,3,4,0]),
(1267,#v[1,4,2,3,6,5,0]),
(1267,#v[1,4,6,2,3,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 245) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 245 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent245
