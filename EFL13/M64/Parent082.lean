module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent082
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,24),(1,36),(2,20),(3,3),(4,18),(5,34),(6,0),(7,0),(8,5),(9,40),(10,0),(11,9),(12,0)]
private theorem fromParent : baseCells (EFL66.models 82) = concreteCells := by decide +kernel
private def links : List Link := [
(19,#v[0,3,1,2,4,5,6]),
(101,#v[0,1,2,3,4,5,6]),
(101,#v[2,5,0,4,3,1,6]),
(101,#v[0,2,1,3,4,5,6]),
(19,#v[0,1,3,2,4,5,6]),
(434,#v[2,0,4,6,1,3,5]),
(101,#v[2,0,5,4,3,1,6]),
(101,#v[2,5,4,0,1,3,6]),
(101,#v[0,2,3,1,5,4,6]),
(19,#v[0,1,2,3,5,4,6]),
(434,#v[2,0,6,4,3,1,5]),
(101,#v[2,0,4,5,1,3,6]),
(101,#v[2,5,4,0,3,1,6]),
(19,#v[0,3,1,2,5,4,6]),
(101,#v[0,2,3,1,4,5,6]),
(19,#v[0,1,2,3,4,5,6]),
(434,#v[2,0,6,4,1,3,5]),
(101,#v[0,1,2,3,5,4,6]),
(101,#v[2,0,4,5,3,1,6]),
(434,#v[6,1,2,3,0,4,5]),
(101,#v[2,5,0,4,1,3,6]),
(434,#v[2,6,0,4,1,3,5]),
(101,#v[2,4,5,0,3,1,6]),
(101,#v[0,2,1,3,5,4,6]),
(101,#v[2,4,0,5,3,1,6]),
(19,#v[0,1,3,2,5,4,6]),
(434,#v[2,6,0,4,3,1,5]),
(101,#v[2,4,5,0,1,3,6]),
(101,#v[2,4,0,5,1,3,6]),
(434,#v[6,2,1,3,0,4,5]),
(434,#v[2,0,4,6,3,1,5]),
(939,#v[6,1,2,3,0,4,5]),
(434,#v[6,2,3,1,0,4,5]),
(101,#v[2,0,5,4,1,3,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 82) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 82 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent082
