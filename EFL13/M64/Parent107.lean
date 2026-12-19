module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent107
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,28),(1,38),(2,32),(3,48),(4,0),(5,9),(6,3),(7,5),(8,0),(9,8),(10,18),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 107) = concreteCells := by decide +kernel
private def links : List Link := [
(189,#v[3,0,6,5,2,1,4]),
(25,#v[5,2,6,4,1,0,3]),
(45,#v[4,1,6,3,0,2,5]),
(389,#v[0,1,2,3,4,6,5]),
(87,#v[0,1,2,6,4,5,3]),
(275,#v[0,3,1,2,6,5,4]),
(92,#v[0,3,2,1,6,5,4]),
(78,#v[5,2,6,3,0,1,4]),
(79,#v[5,2,6,3,0,1,4]),
(141,#v[3,0,6,4,1,2,5]),
(409,#v[4,1,6,3,0,2,5]),
(125,#v[5,2,6,3,0,1,4]),
(46,#v[0,3,1,2,6,5,4]),
(22,#v[4,6,3,5,1,0,2]),
(20,#v[5,2,6,3,0,1,4]),
(18,#v[1,4,6,0,3,5,2]),
(13,#v[5,6,3,4,1,0,2]),
(26,#v[1,4,2,0,6,5,3]),
(196,#v[2,0,1,5,3,6,4]),
(44,#v[0,5,1,2,6,4,3]),
(75,#v[1,0,6,4,2,3,5]),
(468,#v[1,0,2,4,3,6,5]),
(107,#v[0,1,2,3,4,6,5]),
(24,#v[0,6,3,1,5,4,2]),
(28,#v[0,3,6,1,4,5,2]),
(268,#v[4,1,6,3,0,2,5]),
(80,#v[0,1,2,4,5,6,3]),
(271,#v[4,1,6,3,0,2,5]),
(49,#v[5,1,6,3,0,2,4]),
(301,#v[3,0,6,4,1,2,5]),
(51,#v[1,4,6,0,3,5,2]),
(43,#v[0,2,6,1,4,5,3]),
(293,#v[4,1,6,3,0,2,5]),
(274,#v[0,3,1,2,6,5,4]),
(779,#v[4,1,6,3,0,2,5]),
(91,#v[0,3,2,1,6,5,4]),
(21,#v[1,4,6,0,3,5,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 107) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 107 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent107
