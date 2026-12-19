module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent125
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,9),(1,16),(2,32),(3,4),(4,3),(5,42),(6,16),(7,0),(8,5),(9,8),(10,32),(11,22),(12,0)]
private theorem fromParent : baseCells (EFL66.models 125) = concreteCells := by decide +kernel
private def links : List Link := [
(290,#v[0,1,2,5,6,4,3]),
(569,#v[0,3,2,6,4,5,1]),
(775,#v[0,1,2,3,6,5,4]),
(573,#v[0,3,2,6,5,4,1]),
(774,#v[0,1,2,5,6,4,3]),
(481,#v[0,1,3,6,5,4,2]),
(818,#v[0,3,1,6,5,4,2]),
(763,#v[0,1,2,6,5,4,3]),
(1299,#v[0,1,2,3,6,5,4]),
(248,#v[4,6,1,5,2,3,0]),
(507,#v[0,6,2,3,4,5,1]),
(744,#v[0,1,2,3,6,4,5]),
(290,#v[0,1,5,2,4,6,3]),
(248,#v[4,6,5,1,3,2,0]),
(392,#v[2,6,0,4,3,5,1]),
(389,#v[0,2,1,3,6,5,4]),
(910,#v[0,2,1,3,6,5,4]),
(282,#v[4,6,1,3,2,5,0]),
(655,#v[0,6,1,3,4,5,2]),
(518,#v[0,6,3,2,4,5,1]),
(719,#v[0,1,2,3,6,4,5]),
(481,#v[0,1,6,3,4,5,2]),
(774,#v[0,1,5,2,4,6,3]),
(948,#v[1,2,4,0,5,6,3]),
(1272,#v[0,1,2,3,6,4,5]),
(573,#v[0,3,6,2,4,5,1]),
(518,#v[0,6,2,3,5,4,1]),
(948,#v[1,2,0,4,6,5,3]),
(282,#v[4,6,3,1,5,2,0]),
(655,#v[0,6,3,1,5,4,2]),
(392,#v[2,6,4,0,5,3,1]),
(775,#v[0,1,3,2,5,6,4]),
(910,#v[0,2,3,1,5,6,4]),
(719,#v[0,1,3,2,4,6,5]),
(1272,#v[0,1,3,2,4,6,5]),
(569,#v[0,3,6,2,5,4,1]),
(389,#v[0,2,3,1,5,6,4]),
(802,#v[0,6,1,3,4,5,2]),
(538,#v[0,6,2,3,4,5,1]),
(912,#v[0,2,1,3,6,5,4]),
(934,#v[0,2,1,3,6,5,4]),
(1367,#v[0,2,1,3,6,5,4]),
(802,#v[0,6,3,1,5,4,2]),
(1102,#v[0,6,1,2,4,5,3]),
(763,#v[0,1,6,2,4,5,3]),
(1275,#v[0,1,2,3,6,4,5]),
(818,#v[0,3,6,1,4,5,2]),
(1299,#v[0,1,3,2,5,6,4]),
(912,#v[0,2,3,1,5,6,4]),
(1367,#v[0,2,3,1,5,6,4]),
(1275,#v[0,1,3,2,4,6,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 125) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 125 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent125
