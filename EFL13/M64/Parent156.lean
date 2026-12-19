module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent156
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,44),(1,50),(2,0),(3,25),(4,0),(5,20),(6,3),(7,32),(8,0),(9,5),(10,10),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 156) = concreteCells := by decide +kernel
private def links : List Link := [
(85,#v[1,0,4,2,6,3,5]),
(7,#v[1,5,0,6,2,4,3]),
(85,#v[1,4,0,6,2,3,5]),
(7,#v[1,0,5,2,6,4,3]),
(130,#v[1,0,4,2,3,6,5]),
(16,#v[1,0,4,2,3,6,5]),
(148,#v[0,1,3,2,6,4,5]),
(89,#v[2,4,0,6,1,3,5]),
(133,#v[1,4,0,6,2,3,5]),
(410,#v[1,4,0,6,2,3,5]),
(89,#v[2,0,4,1,6,3,5]),
(148,#v[0,3,1,6,2,4,5]),
(39,#v[0,3,2,1,6,5,4]),
(21,#v[1,0,4,2,6,3,5]),
(14,#v[0,1,2,6,3,5,4]),
(11,#v[2,5,0,6,1,3,4]),
(11,#v[2,0,5,1,6,3,4]),
(21,#v[1,4,0,6,2,3,5]),
(39,#v[0,2,3,6,1,5,4]),
(2,#v[0,4,1,2,6,5,3]),
(1,#v[0,1,2,6,3,5,4]),
(2,#v[0,1,4,6,2,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 156) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 156 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent156
