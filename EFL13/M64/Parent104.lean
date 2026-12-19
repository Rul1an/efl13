module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent104
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,42),(1,48),(2,0),(3,9),(4,3),(5,5),(6,28),(7,36),(8,0),(9,18),(10,0),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 104) = concreteCells := by decide +kernel
private def links : List Link := [
(27,#v[4,3,2,6,0,1,5]),
(197,#v[4,3,1,6,0,2,5]),
(15,#v[1,0,4,6,2,3,5]),
(36,#v[2,5,0,1,6,3,4]),
(36,#v[2,0,5,1,3,6,4]),
(156,#v[1,4,0,2,6,3,5]),
(28,#v[3,0,4,6,1,2,5]),
(119,#v[4,2,3,6,0,1,5]),
(28,#v[3,4,0,6,2,1,5]),
(27,#v[4,2,3,6,1,0,5]),
(22,#v[4,2,3,6,0,1,5]),
(121,#v[4,3,2,6,1,0,5]),
(121,#v[4,2,3,6,0,1,5]),
(22,#v[4,3,2,6,1,0,5]),
(197,#v[4,1,3,6,2,0,5]),
(129,#v[4,1,3,6,0,2,5]),
(8,#v[0,3,2,1,6,5,4]),
(129,#v[4,3,1,6,2,0,5]),
(450,#v[4,2,3,6,0,1,5]),
(1,#v[0,1,2,6,5,4,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 104) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 104 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent104
