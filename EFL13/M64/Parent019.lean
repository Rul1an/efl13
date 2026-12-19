module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent019
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,24),(1,40),(2,18),(3,5),(4,48),(5,3),(6,0),(7,9),(8,0),(9,36),(10,6),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 19) = concreteCells := by decide +kernel
private def links : List Link := [
(106,#v[2,0,1,5,3,4,6]),
(104,#v[1,2,0,4,5,3,6]),
(18,#v[1,2,0,4,5,3,6]),
(353,#v[1,2,0,4,5,3,6]),
(59,#v[0,1,2,3,4,5,6]),
(106,#v[0,2,1,3,5,4,6]),
(18,#v[1,0,2,4,3,5,6]),
(59,#v[0,2,1,3,5,4,6]),
(104,#v[1,0,2,4,3,5,6]),
(106,#v[2,1,0,5,4,3,6]),
(353,#v[1,0,2,4,3,5,6]),
(106,#v[0,1,2,3,4,5,6]),
(59,#v[3,5,4,0,2,1,6]),
(66,#v[1,2,0,4,5,3,6]),
(350,#v[3,6,4,0,2,1,5]),
(66,#v[0,1,2,3,4,5,6]),
(4,#v[0,1,2,3,4,5,6]),
(106,#v[1,0,2,4,3,5,6]),
(353,#v[4,3,5,1,0,2,6]),
(106,#v[1,2,0,4,5,3,6]),
(59,#v[2,0,1,5,3,4,6]),
(353,#v[0,1,2,3,4,5,6]),
(104,#v[0,1,2,3,4,5,6]),
(18,#v[0,1,2,3,4,5,6]),
(353,#v[4,5,3,1,2,0,6]),
(59,#v[3,4,5,0,1,2,6]),
(350,#v[6,3,4,2,0,1,5]),
(66,#v[1,0,2,4,3,5,6]),
(59,#v[5,3,4,2,0,1,6]),
(350,#v[3,4,6,0,1,2,5]),
(353,#v[3,4,5,0,1,2,6]),
(888,#v[6,3,4,2,0,1,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 19) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 19 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent019
