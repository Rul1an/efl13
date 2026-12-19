module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent181
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,8),(1,10),(2,0),(3,3),(4,4),(5,0),(6,32),(7,8),(8,32),(9,5),(10,49),(11,16),(12,22)]
private theorem fromParent : baseCells (EFL66.models 181) = concreteCells := by decide +kernel
private def links : List Link := [
(648,#v[6,0,5,1,3,4,2]),
(1003,#v[2,0,1,3,6,5,4]),
(1313,#v[1,0,2,3,6,4,5]),
(770,#v[0,1,2,4,6,3,5]),
(771,#v[1,0,6,2,3,5,4]),
(808,#v[1,0,2,3,6,5,4]),
(804,#v[1,0,2,3,6,4,5]),
(716,#v[0,1,2,4,6,3,5]),
(400,#v[2,6,0,4,3,5,1]),
(491,#v[6,1,5,2,4,3,0]),
(498,#v[6,1,5,2,3,4,0]),
(473,#v[1,2,0,5,6,4,3]),
(565,#v[2,1,0,4,6,5,3]),
(531,#v[2,0,1,3,6,5,4]),
(270,#v[1,0,6,2,3,5,4]),
(257,#v[0,1,2,4,6,3,5]),
(234,#v[0,2,3,5,6,1,4]),
(484,#v[1,0,6,3,2,5,4]),
(946,#v[1,2,0,5,6,4,3]),
(1262,#v[0,1,2,4,6,3,5]),
(773,#v[0,1,2,5,6,3,4]),
(828,#v[0,1,6,4,3,5,2]),
(762,#v[0,1,2,5,6,4,3]),
(713,#v[0,1,2,4,6,3,5]),
(472,#v[1,2,0,5,6,4,3]),
(463,#v[1,2,0,5,6,4,3]),
(464,#v[3,6,0,4,2,5,1]),
(488,#v[0,1,6,5,3,4,2]),
(271,#v[0,1,2,5,6,3,4]),
(489,#v[0,1,6,4,3,5,2]),
(761,#v[1,6,0,5,3,4,2]),
(1080,#v[1,2,0,4,6,3,5]),
(665,#v[0,6,1,5,3,4,2]),
(593,#v[1,6,0,5,2,4,3]),
(1360,#v[0,1,2,4,6,3,5]),
(925,#v[0,2,1,5,6,3,4]),
(1000,#v[2,1,0,4,6,5,3]),
(894,#v[0,1,2,4,6,3,5]),
(1298,#v[0,1,2,4,6,3,5]),
(1321,#v[1,0,6,3,2,5,4]),
(1307,#v[1,0,2,3,6,4,5]),
(1261,#v[0,1,2,4,6,3,5]),
(1260,#v[0,1,2,4,6,3,5]),
(826,#v[1,0,6,3,2,5,4]),
(759,#v[0,1,2,4,6,3,5]),
(685,#v[0,2,3,5,6,1,4]),
(953,#v[1,0,6,3,2,5,4]),
(399,#v[2,6,0,5,3,4,1]),
(443,#v[2,6,0,5,3,4,1]),
(286,#v[6,3,5,4,1,2,0]),
(409,#v[0,2,1,5,6,3,4]),
(273,#v[6,4,3,5,1,2,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 181) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 181 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent181
