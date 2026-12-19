module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent147
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,24),(1,38),(2,5),(3,20),(4,32),(5,0),(6,10),(7,41),(8,16),(9,0),(10,0),(11,3),(12,0)]
private theorem fromParent : baseCells (EFL66.models 147) = concreteCells := by decide +kernel
private def links : List Link := [
(143,#v[0,1,3,2,4,6,5]),
(11,#v[1,0,3,2,4,6,5]),
(127,#v[1,0,3,2,4,6,5]),
(115,#v[0,1,2,3,4,6,5]),
(29,#v[1,6,0,5,3,2,4]),
(446,#v[0,1,2,3,4,6,5]),
(163,#v[1,2,0,4,3,6,5]),
(198,#v[1,2,4,0,3,6,5]),
(565,#v[0,2,3,1,4,6,5]),
(124,#v[2,0,3,1,4,6,5]),
(33,#v[0,1,6,4,5,3,2]),
(9,#v[6,5,2,3,0,4,1]),
(172,#v[0,1,3,2,4,6,5]),
(159,#v[2,1,4,0,3,6,5]),
(453,#v[2,0,3,1,4,6,5]),
(8,#v[6,5,2,3,0,4,1]),
(115,#v[1,0,3,2,4,6,5]),
(11,#v[0,1,2,3,4,6,5]),
(29,#v[6,1,5,0,3,2,4]),
(127,#v[0,1,2,3,4,6,5]),
(143,#v[1,0,2,3,4,6,5]),
(446,#v[1,0,3,2,4,6,5]),
(163,#v[2,1,4,0,3,6,5]),
(124,#v[0,2,1,3,4,6,5]),
(120,#v[0,1,2,3,4,6,5]),
(445,#v[0,1,2,3,4,6,5]),
(162,#v[1,2,0,4,3,6,5]),
(9,#v[5,6,3,2,0,4,1]),
(17,#v[6,2,5,0,1,3,4]),
(159,#v[1,2,0,4,3,6,5]),
(453,#v[0,2,1,3,4,6,5]),
(198,#v[2,1,0,4,3,6,5]),
(565,#v[2,0,1,3,4,6,5]),
(451,#v[0,1,2,3,4,6,5]),
(131,#v[2,3,0,4,1,6,5]),
(944,#v[0,1,2,3,4,6,5]),
(484,#v[1,2,0,4,3,6,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 147) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 147 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent147
