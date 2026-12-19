module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent070
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,20),(1,32),(2,0),(3,0),(4,32),(5,9),(6,0),(7,56),(8,3),(9,14),(10,18),(11,5),(12,0)]
private theorem fromParent : baseCells (EFL66.models 70) = concreteCells := by decide +kernel
private def links : List Link := [
(195,#v[2,0,6,1,3,5,4]),
(21,#v[0,1,2,6,4,5,3]),
(11,#v[0,6,1,2,5,4,3]),
(564,#v[2,0,6,1,3,5,4]),
(148,#v[1,0,2,6,3,5,4]),
(89,#v[0,6,1,2,4,5,3]),
(556,#v[3,0,1,6,2,4,5]),
(180,#v[2,0,1,6,3,5,4]),
(86,#v[0,6,1,2,4,5,3]),
(100,#v[0,1,2,3,4,5,6]),
(195,#v[2,6,0,1,3,5,4]),
(86,#v[0,1,6,2,4,5,3]),
(21,#v[0,2,1,6,4,5,3]),
(11,#v[0,1,6,2,5,4,3]),
(538,#v[2,0,1,6,3,5,4]),
(1023,#v[3,0,1,6,2,4,5]),
(537,#v[3,0,1,6,2,4,5]),
(464,#v[1,6,0,2,3,5,4]),
(437,#v[0,1,2,3,4,5,6]),
(564,#v[2,6,0,1,3,5,4]),
(464,#v[1,0,6,2,3,5,4]),
(148,#v[1,2,0,6,3,5,4]),
(85,#v[0,6,1,2,4,5,3]),
(85,#v[0,1,6,2,4,5,3]),
(89,#v[0,1,6,2,4,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 70) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 70 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent070
