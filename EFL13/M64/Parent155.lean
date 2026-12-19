module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent155
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,20),(1,25),(2,32),(3,0),(4,5),(5,32),(6,0),(7,16),(8,44),(9,3),(10,2),(11,10),(12,0)]
private theorem fromParent : baseCells (EFL66.models 155) = concreteCells := by decide +kernel
private def links : List Link := [
(503,#v[0,2,3,1,6,5,4]),
(173,#v[0,4,1,2,6,5,3]),
(109,#v[1,0,4,2,6,5,3]),
(43,#v[0,1,2,6,3,5,4]),
(978,#v[0,2,3,1,6,5,4]),
(488,#v[0,4,1,2,6,5,3]),
(470,#v[0,1,3,2,6,5,4]),
(229,#v[0,1,2,6,3,5,4]),
(480,#v[1,4,0,2,3,6,5]),
(94,#v[2,0,5,3,6,4,1]),
(954,#v[1,4,0,2,3,6,5]),
(388,#v[1,0,4,2,6,5,3]),
(494,#v[0,2,5,1,6,4,3]),
(767,#v[1,4,0,6,2,3,5]),
(398,#v[2,5,0,6,1,3,4]),
(259,#v[1,5,0,6,2,3,4]),
(269,#v[1,4,0,6,2,3,5]),
(252,#v[1,4,0,6,2,3,5]),
(126,#v[6,5,2,3,0,4,1]),
(91,#v[2,0,6,3,5,4,1]),
(42,#v[0,1,4,6,2,5,3]),
(142,#v[2,5,1,6,0,4,3]),
(144,#v[2,5,1,6,0,4,3]),
(141,#v[2,5,1,6,0,4,3]),
(984,#v[0,2,3,1,6,5,4]),
(288,#v[6,4,1,3,0,5,2]),
(274,#v[1,0,6,3,5,4,2]),
(232,#v[0,2,3,6,1,5,4]),
(894,#v[2,5,0,6,1,3,4]),
(801,#v[0,3,1,6,2,4,5]),
(713,#v[1,5,0,6,2,3,4]),
(817,#v[0,3,1,6,2,4,5]),
(802,#v[0,3,1,6,2,4,5]),
(1265,#v[1,4,0,6,2,3,5]),
(517,#v[1,4,2,6,0,5,3]),
(456,#v[2,5,1,6,0,4,3]),
(531,#v[1,4,2,6,0,5,3]),
(518,#v[0,3,2,6,1,5,4]),
(250,#v[1,5,0,6,2,4,3]),
(389,#v[1,0,4,2,6,5,3]),
(129,#v[6,4,2,3,0,5,1]),
(123,#v[6,5,1,3,0,4,2]),
(138,#v[2,5,1,6,0,4,3]),
(197,#v[1,4,2,6,0,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 155) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 155 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent155
