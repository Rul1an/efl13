module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent005
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,24),(2,5),(3,32),(4,0),(5,20),(6,0),(7,9),(8,0),(9,48),(10,32),(11,3),(12,6)]
private theorem fromParent : baseCells (EFL66.models 5) = concreteCells := by decide +kernel
private def links : List Link := [
(120,#v[0,1,3,2,4,5,6]),
(451,#v[0,1,3,2,4,5,6]),
(119,#v[0,1,3,2,4,5,6]),
(358,#v[0,1,2,3,4,5,6]),
(64,#v[0,1,2,3,4,5,6]),
(361,#v[0,1,2,3,4,5,6]),
(890,#v[0,1,2,3,4,5,6]),
(356,#v[0,1,2,3,4,5,6]),
(64,#v[1,0,3,2,4,5,6]),
(361,#v[1,0,3,2,4,5,6]),
(328,#v[0,1,2,3,4,5,6]),
(185,#v[0,1,2,3,4,5,6]),
(64,#v[0,1,3,2,4,5,6]),
(864,#v[0,1,3,2,6,5,4]),
(561,#v[0,1,2,3,4,5,6]),
(361,#v[0,1,3,2,4,5,6]),
(358,#v[1,0,3,2,4,5,6]),
(890,#v[1,0,3,2,4,5,6]),
(356,#v[1,0,3,2,4,5,6]),
(328,#v[0,1,3,2,4,5,6]),
(874,#v[0,1,2,3,4,6,5]),
(358,#v[1,0,2,3,4,5,6]),
(560,#v[0,1,2,3,4,5,6]),
(358,#v[0,1,3,2,4,5,6]),
(64,#v[1,0,2,3,4,5,6]),
(185,#v[0,1,3,2,4,5,6]),
(120,#v[0,1,2,3,4,5,6]),
(864,#v[0,1,2,3,6,5,4]),
(361,#v[1,0,2,3,4,5,6]),
(561,#v[0,1,3,2,4,5,6]),
(890,#v[1,0,2,3,4,5,6]),
(1346,#v[0,1,2,3,6,5,4]),
(873,#v[0,1,2,3,4,6,5]),
(1035,#v[0,1,2,3,4,5,6]),
(890,#v[0,1,3,2,4,5,6]),
(356,#v[1,0,2,3,4,5,6]),
(451,#v[0,1,2,3,4,5,6]),
(558,#v[0,1,2,3,4,5,6]),
(356,#v[0,1,3,2,4,5,6]),
(119,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 5) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 5 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent005
