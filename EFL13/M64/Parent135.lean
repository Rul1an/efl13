module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent135
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,22),(1,25),(2,32),(3,12),(4,0),(5,32),(6,0),(7,16),(8,5),(9,0),(10,32),(11,3),(12,10)]
private theorem fromParent : baseCells (EFL66.models 135) = concreteCells := by decide +kernel
private def links : List Link := [
(555,#v[0,2,3,1,6,5,4]),
(1022,#v[0,2,3,1,6,5,4]),
(555,#v[2,0,1,3,6,5,4]),
(1022,#v[2,0,1,3,6,5,4]),
(449,#v[0,1,2,3,6,5,4]),
(122,#v[0,1,2,3,6,5,4]),
(168,#v[0,2,1,3,4,5,6]),
(941,#v[0,1,2,3,6,4,5]),
(441,#v[0,1,2,3,6,4,5]),
(449,#v[2,0,3,1,6,5,4]),
(449,#v[2,3,0,1,6,5,4]),
(449,#v[0,2,1,3,6,5,4]),
(122,#v[2,0,3,1,6,5,4]),
(122,#v[2,3,0,1,6,5,4]),
(122,#v[0,2,1,3,6,5,4]),
(168,#v[0,1,2,3,4,5,6]),
(943,#v[0,1,2,3,6,5,4]),
(448,#v[0,1,2,3,6,5,4]),
(490,#v[0,3,1,2,6,5,4]),
(171,#v[6,0,4,1,3,5,2]),
(940,#v[0,1,2,3,6,4,5]),
(943,#v[2,0,3,1,6,5,4]),
(1373,#v[0,1,2,3,6,4,5]),
(943,#v[2,3,0,1,6,5,4]),
(943,#v[0,2,1,3,6,5,4]),
(448,#v[2,0,3,1,6,5,4]),
(448,#v[2,3,0,1,6,5,4]),
(448,#v[0,2,1,3,6,5,4]),
(490,#v[0,1,3,2,6,5,4]),
(171,#v[6,4,0,1,3,5,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 135) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 135 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent135
