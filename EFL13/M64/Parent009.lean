module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent009
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,20),(2,9),(3,0),(4,56),(5,32),(6,0),(7,3),(8,0),(9,16),(10,6),(11,32),(12,5)]
private theorem fromParent : baseCells (EFL66.models 9) = concreteCells := by decide +kernel
private def links : List Link := [
(348,#v[0,1,2,3,4,5,6]),
(56,#v[0,1,2,3,4,5,6]),
(339,#v[0,1,2,3,4,5,6]),
(884,#v[0,1,2,3,4,5,6]),
(359,#v[0,1,2,3,4,5,6]),
(446,#v[1,0,2,3,4,5,6]),
(62,#v[0,1,2,3,4,5,6]),
(115,#v[1,0,2,3,4,5,6]),
(121,#v[1,0,2,3,4,5,6]),
(348,#v[1,0,2,3,4,5,6]),
(56,#v[1,0,2,3,4,5,6]),
(324,#v[0,1,2,3,6,5,4]),
(862,#v[0,1,2,3,6,5,4]),
(557,#v[0,1,2,3,4,5,6]),
(182,#v[0,1,2,3,4,5,6]),
(339,#v[1,0,2,3,4,5,6]),
(884,#v[1,0,2,3,4,5,6]),
(359,#v[1,0,2,3,4,5,6]),
(446,#v[0,1,2,3,4,5,6]),
(62,#v[1,0,2,3,4,5,6]),
(115,#v[0,1,2,3,4,5,6]),
(121,#v[0,1,2,3,4,5,6]),
(868,#v[0,1,2,3,4,6,5]),
(543,#v[0,1,2,3,4,5,6]),
(411,#v[0,1,2,3,4,5,6]),
(411,#v[1,0,2,3,4,5,6]),
(869,#v[0,1,2,3,4,6,5]),
(550,#v[0,1,2,3,4,5,6]),
(328,#v[0,1,2,3,4,6,5]),
(414,#v[0,1,2,3,4,5,6]),
(414,#v[1,0,2,3,4,5,6]),
(1031,#v[0,1,2,3,4,5,6]),
(1350,#v[0,1,3,2,6,4,5]),
(864,#v[0,1,3,2,6,4,5]),
(930,#v[0,1,2,3,4,5,6]),
(930,#v[1,0,2,3,4,5,6]),
(563,#v[0,1,2,3,4,5,6]),
(416,#v[0,1,2,3,4,5,6]),
(416,#v[1,0,2,3,4,5,6]),
(186,#v[0,1,2,3,4,5,6]),
(90,#v[0,1,2,3,4,5,6]),
(90,#v[1,0,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 9) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 9 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent009
