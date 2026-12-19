module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent239
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,22),(1,42),(2,4),(3,0),(4,13),(5,0),(6,0),(7,49),(8,32),(9,8),(10,16),(11,0),(12,3)]
private theorem fromParent : baseCells (EFL66.models 239) = concreteCells := by decide +kernel
private def links : List Link := [
(311,#v[1,0,3,6,4,2,5]),
(166,#v[1,0,3,6,5,2,4]),
(166,#v[1,0,5,2,3,6,4]),
(7,#v[5,6,3,1,4,2,0]),
(166,#v[1,0,2,5,6,3,4]),
(7,#v[5,6,1,3,2,4,0]),
(311,#v[1,0,6,3,2,4,5]),
(166,#v[1,0,6,3,2,5,4]),
(487,#v[0,1,2,6,5,3,4]),
(166,#v[0,1,2,6,5,3,4]),
(172,#v[0,1,2,6,5,3,4]),
(175,#v[6,5,0,1,3,4,2]),
(175,#v[5,6,0,3,1,4,2]),
(41,#v[6,2,1,3,4,5,0]),
(7,#v[6,5,1,2,3,4,0]),
(8,#v[6,5,2,1,4,3,0]),
(8,#v[6,5,3,4,1,2,0]),
(14,#v[6,3,1,4,5,2,0]),
(8,#v[6,5,1,2,3,4,0]),
(12,#v[6,3,1,2,4,5,0]),
(12,#v[3,6,1,4,2,5,0]),
(311,#v[0,1,3,4,6,2,5]),
(166,#v[0,1,3,5,6,2,4]),
(166,#v[0,1,5,3,2,6,4]),
(829,#v[0,1,6,2,3,4,5]),
(311,#v[0,1,6,2,3,4,5]),
(487,#v[1,0,3,6,5,2,4]),
(487,#v[0,1,6,2,3,5,4]),
(487,#v[1,0,6,3,2,5,4]),
(217,#v[1,2,6,0,3,4,5]),
(166,#v[0,1,6,2,3,5,4]),
(175,#v[5,6,3,0,4,1,2]),
(175,#v[6,5,3,4,0,1,2]),
(41,#v[6,2,5,4,3,1,0]),
(172,#v[0,1,6,2,3,5,4]),
(41,#v[6,2,3,1,5,4,0]),
(41,#v[6,2,4,5,1,3,0]),
(7,#v[6,5,3,4,1,2,0]),
(8,#v[6,5,4,3,2,1,0]),
(12,#v[3,6,4,1,5,2,0]),
(12,#v[6,3,4,5,1,2,0]),
(14,#v[6,3,4,1,2,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 239) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 239 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent239
