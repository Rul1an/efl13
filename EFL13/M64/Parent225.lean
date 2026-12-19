module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent225
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,38),(1,41),(2,0),(3,12),(4,0),(5,0),(6,0),(7,32),(8,21),(9,0),(10,16),(11,3),(12,26)]
private theorem fromParent : baseCells (EFL66.models 225) = concreteCells := by decide +kernel
private def links : List Link := [
(169,#v[1,0,3,2,6,4,5]),
(31,#v[1,0,3,2,6,4,5]),
(169,#v[0,1,2,3,6,4,5]),
(31,#v[0,1,2,3,6,4,5]),
(174,#v[0,1,2,3,6,4,5]),
(35,#v[3,1,6,4,5,0,2]),
(35,#v[1,3,6,4,0,5,2]),
(40,#v[0,2,1,3,6,5,4]),
(490,#v[0,1,2,3,6,4,5]),
(168,#v[0,1,3,2,4,6,5]),
(169,#v[0,1,3,2,4,6,5]),
(168,#v[0,1,2,3,6,4,5]),
(174,#v[2,3,0,1,6,4,5]),
(169,#v[1,0,2,3,4,6,5]),
(31,#v[0,1,3,2,4,6,5]),
(33,#v[0,1,2,3,6,4,5]),
(35,#v[6,4,3,1,5,0,2]),
(31,#v[1,0,2,3,4,6,5]),
(35,#v[6,4,1,3,0,5,2]),
(1,#v[4,5,6,3,1,2,0]),
(3,#v[6,3,4,2,5,0,1]),
(3,#v[6,3,2,4,0,5,1]),
(1,#v[6,3,4,5,1,2,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 225) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 225 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent225
