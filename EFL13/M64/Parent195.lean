module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent195
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,16),(2,32),(3,14),(4,16),(5,32),(6,3),(7,24),(8,4),(9,0),(10,0),(11,2),(12,41)]
private theorem fromParent : baseCells (EFL66.models 195) = concreteCells := by decide +kernel
private def links : List Link := [
(219,#v[6,5,3,4,1,2,0]),
(598,#v[1,0,6,2,4,5,3]),
(453,#v[2,0,6,3,4,5,1]),
(232,#v[0,2,4,6,5,1,3]),
(665,#v[0,1,3,6,5,2,4]),
(455,#v[2,0,6,3,5,4,1]),
(597,#v[1,0,6,2,5,4,3]),
(452,#v[1,0,6,3,5,4,2]),
(1080,#v[1,0,6,2,4,5,3]),
(796,#v[1,0,6,3,4,5,2]),
(230,#v[0,2,3,6,5,1,4]),
(219,#v[6,3,5,4,1,2,0]),
(303,#v[1,2,0,6,5,4,3]),
(624,#v[0,1,2,6,5,3,4]),
(303,#v[1,0,2,6,5,4,3]),
(991,#v[0,2,3,1,4,6,5]),
(453,#v[2,6,0,3,4,5,1]),
(598,#v[1,6,0,2,4,5,3]),
(804,#v[1,2,0,6,5,4,3]),
(540,#v[2,0,1,6,5,4,3]),
(300,#v[1,2,0,6,4,5,3]),
(1103,#v[0,1,2,6,5,3,4]),
(804,#v[1,0,2,6,5,4,3]),
(621,#v[0,1,2,6,4,5,3]),
(300,#v[1,0,2,6,4,5,3]),
(674,#v[0,2,3,6,5,1,4]),
(232,#v[0,4,2,6,5,1,3]),
(455,#v[2,6,0,3,5,4,1]),
(665,#v[0,3,1,6,5,2,4]),
(301,#v[1,2,0,6,5,4,3]),
(620,#v[0,1,2,6,5,3,4]),
(301,#v[1,0,2,6,5,4,3]),
(766,#v[0,2,1,6,5,3,4]),
(545,#v[3,0,1,6,5,4,2]),
(1155,#v[0,1,2,6,5,3,4]),
(766,#v[0,1,2,6,5,3,4]),
(1399,#v[0,2,3,1,4,6,5]),
(452,#v[1,6,0,3,5,4,2]),
(597,#v[1,6,0,2,5,4,3]),
(796,#v[1,6,0,3,4,5,2]),
(1080,#v[1,6,0,2,4,5,3]),
(802,#v[1,2,0,6,5,4,3]),
(538,#v[2,0,1,6,5,4,3]),
(1100,#v[0,1,2,6,4,3,5]),
(802,#v[1,0,2,6,5,4,3]),
(1261,#v[0,2,1,6,5,3,4]),
(993,#v[2,0,1,6,5,4,3]),
(803,#v[1,2,0,6,5,4,3]),
(539,#v[2,0,1,6,5,4,3]),
(1261,#v[0,1,2,6,5,3,4]),
(1101,#v[0,1,2,6,5,3,4]),
(803,#v[1,0,2,6,5,4,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 195) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 195 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent195
