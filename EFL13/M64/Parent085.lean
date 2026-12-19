module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent085
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,24),(1,32),(2,32),(3,46),(4,0),(5,18),(6,5),(7,3),(8,9),(9,20),(10,0),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 85) = concreteCells := by decide +kernel
private def links : List Link := [
(100,#v[0,1,2,3,4,6,5]),
(16,#v[0,1,3,2,4,5,6]),
(16,#v[0,3,1,2,4,5,6]),
(130,#v[0,1,3,2,4,5,6]),
(130,#v[0,3,1,2,4,5,6]),
(437,#v[0,1,2,3,4,6,5]),
(100,#v[0,3,1,2,4,6,5]),
(100,#v[4,1,3,2,0,6,5]),
(100,#v[4,3,1,2,0,6,5]),
(100,#v[4,1,2,3,0,6,5]),
(100,#v[0,1,3,2,4,6,5]),
(433,#v[0,1,2,3,4,6,5]),
(16,#v[0,2,3,1,4,5,6]),
(16,#v[0,2,1,3,4,5,6]),
(16,#v[0,3,2,1,4,5,6]),
(16,#v[0,1,2,3,4,5,6]),
(432,#v[0,1,2,3,4,6,5]),
(130,#v[0,2,3,1,4,5,6]),
(130,#v[0,2,1,3,4,5,6]),
(437,#v[0,3,1,2,4,6,5]),
(437,#v[4,1,3,2,0,6,5]),
(130,#v[0,3,2,1,4,5,6]),
(437,#v[4,3,1,2,0,6,5]),
(130,#v[0,1,2,3,4,5,6]),
(437,#v[4,1,2,3,0,6,5]),
(437,#v[0,1,3,2,4,6,5]),
(938,#v[0,1,2,3,4,6,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 85) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 85 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent085
