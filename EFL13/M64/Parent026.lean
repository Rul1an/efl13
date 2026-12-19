module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent026
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,28),(1,40),(2,18),(3,0),(4,48),(5,6),(6,0),(7,9),(8,3),(9,5),(10,0),(11,32),(12,0)]
private theorem fromParent : baseCells (EFL66.models 26) = concreteCells := by decide +kernel
private def links : List Link := [
(355,#v[0,1,2,3,4,5,6]),
(206,#v[0,1,2,3,4,5,6]),
(60,#v[0,1,2,3,4,5,6]),
(37,#v[0,1,2,3,4,5,6]),
(56,#v[0,2,1,3,6,5,4]),
(21,#v[1,0,2,4,3,5,6]),
(108,#v[0,1,2,3,4,5,6]),
(412,#v[3,0,1,6,2,4,5]),
(202,#v[1,0,2,4,3,5,6]),
(107,#v[1,0,2,4,3,5,6]),
(330,#v[0,2,1,3,6,5,4]),
(71,#v[1,2,0,6,3,5,4]),
(134,#v[1,0,2,4,3,5,6]),
(58,#v[0,2,1,3,6,5,4]),
(6,#v[0,2,1,6,4,5,3]),
(26,#v[3,5,6,0,2,1,4]),
(107,#v[0,1,2,3,4,5,6]),
(412,#v[0,3,1,2,6,4,5]),
(56,#v[2,0,1,6,3,5,4]),
(202,#v[0,1,2,3,4,5,6]),
(108,#v[1,0,2,4,3,5,6]),
(504,#v[4,3,6,1,0,2,5]),
(134,#v[0,1,2,3,4,5,6]),
(140,#v[5,3,6,2,0,1,4]),
(330,#v[2,0,1,6,3,5,4]),
(578,#v[0,1,2,3,4,5,6]),
(504,#v[3,4,6,0,1,2,5]),
(928,#v[3,0,1,6,2,4,5]),
(415,#v[3,0,1,6,2,4,5]),
(58,#v[2,0,1,6,3,5,4]),
(204,#v[0,1,2,3,4,5,6]),
(140,#v[3,5,6,0,2,1,4]),
(21,#v[0,1,2,3,4,5,6]),
(26,#v[5,3,6,2,0,1,4])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 26) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 26 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent026
