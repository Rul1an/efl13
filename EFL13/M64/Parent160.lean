module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent160
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,20),(1,38),(2,0),(3,0),(4,0),(5,10),(6,32),(7,5),(8,8),(9,3),(10,0),(11,57),(12,16)]
private theorem fromParent : baseCells (EFL66.models 160) = concreteCells := by decide +kernel
private def links : List Link := [
(460,#v[1,0,2,3,4,6,5]),
(82,#v[0,1,2,3,4,6,5]),
(136,#v[1,0,2,3,4,6,5]),
(143,#v[1,0,2,3,5,6,4]),
(166,#v[0,2,1,4,3,5,6]),
(7,#v[0,1,2,3,4,6,5]),
(27,#v[1,0,2,3,5,6,4]),
(31,#v[0,6,1,5,4,3,2]),
(7,#v[6,1,5,0,4,3,2]),
(391,#v[0,1,2,3,4,6,5]),
(113,#v[0,1,2,3,4,6,5]),
(113,#v[0,2,1,4,3,6,5]),
(10,#v[0,1,2,3,4,6,5]),
(1007,#v[2,0,1,3,4,6,5]),
(460,#v[1,2,0,4,3,6,5]),
(519,#v[2,0,1,3,4,6,5]),
(580,#v[2,0,1,3,4,6,5]),
(571,#v[2,0,1,3,4,6,5]),
(580,#v[2,1,0,4,3,6,5]),
(515,#v[2,0,1,3,4,6,5]),
(571,#v[2,1,0,4,3,6,5]),
(136,#v[1,2,0,4,3,6,5]),
(166,#v[0,1,2,3,4,5,6]),
(143,#v[1,2,0,5,3,6,4]),
(161,#v[1,0,6,3,5,2,4]),
(190,#v[2,0,1,3,4,6,5]),
(161,#v[1,6,0,5,3,2,4]),
(190,#v[2,1,0,4,3,6,5]),
(76,#v[2,0,6,1,5,3,4]),
(45,#v[6,4,1,3,0,5,2]),
(45,#v[6,1,4,0,3,5,2]),
(206,#v[2,0,1,3,4,6,5]),
(76,#v[2,6,0,5,1,3,4]),
(31,#v[0,1,6,4,5,3,2]),
(27,#v[1,2,0,5,3,6,4]),
(7,#v[6,5,1,4,0,3,2]),
(16,#v[2,0,6,1,5,3,4]),
(25,#v[6,5,2,4,1,3,0]),
(25,#v[6,2,5,1,4,3,0]),
(37,#v[2,0,1,3,4,6,5]),
(16,#v[2,6,0,5,1,3,4]),
(27,#v[6,4,2,3,1,5,0]),
(27,#v[6,2,4,1,3,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 160) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 160 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent160
