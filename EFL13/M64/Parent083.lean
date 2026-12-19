module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent083
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,24),(1,34),(2,32),(3,44),(4,5),(5,20),(6,3),(7,0),(8,9),(9,0),(10,18),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 83) = concreteCells := by decide +kernel
private def links : List Link := [
(15,#v[0,1,3,2,4,5,6]),
(103,#v[0,3,1,2,4,6,5]),
(17,#v[0,1,6,2,5,4,3]),
(38,#v[6,0,4,5,3,2,1]),
(153,#v[1,4,0,2,3,6,5]),
(131,#v[0,1,3,2,4,5,6]),
(208,#v[2,4,0,1,3,6,5]),
(476,#v[1,4,0,2,3,6,5]),
(103,#v[4,3,2,1,0,6,5]),
(103,#v[0,3,2,1,4,6,5]),
(15,#v[0,1,2,3,4,5,6]),
(103,#v[4,3,1,2,0,6,5]),
(558,#v[2,4,0,1,3,6,5]),
(153,#v[3,4,2,0,1,6,5]),
(38,#v[3,0,5,4,6,2,1]),
(38,#v[6,0,5,4,3,2,1]),
(153,#v[1,4,2,0,3,6,5]),
(17,#v[5,1,6,2,0,4,3]),
(186,#v[3,4,0,1,2,6,5]),
(153,#v[3,4,0,2,1,6,5]),
(559,#v[2,4,0,1,3,6,5]),
(186,#v[2,4,0,1,3,6,5]),
(38,#v[3,0,4,5,6,2,1]),
(110,#v[4,1,2,3,0,5,6]),
(435,#v[0,1,2,3,4,5,6]),
(110,#v[0,1,2,3,4,5,6]),
(476,#v[3,4,2,0,1,6,5]),
(208,#v[3,4,1,0,2,6,5]),
(208,#v[2,4,1,0,3,6,5]),
(131,#v[0,1,2,3,4,5,6]),
(476,#v[1,4,2,0,3,6,5]),
(563,#v[3,4,0,1,2,6,5]),
(476,#v[3,4,0,2,1,6,5]),
(208,#v[3,4,0,1,2,6,5]),
(563,#v[2,4,0,1,3,6,5]),
(1034,#v[2,4,0,1,3,6,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 83) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 83 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent083
