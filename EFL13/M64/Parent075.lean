module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent075
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,14),(1,18),(2,32),(3,5),(4,8),(5,0),(6,52),(7,0),(8,9),(9,0),(10,16),(11,32),(12,3)]
private theorem fromParent : baseCells (EFL66.models 75) = concreteCells := by decide +kernel
private def links : List Link := [
(372,#v[0,1,2,3,4,5,6]),
(52,#v[4,3,6,5,0,2,1]),
(911,#v[0,1,2,3,4,5,6]),
(388,#v[0,1,2,3,4,5,6]),
(48,#v[0,1,6,2,5,4,3]),
(193,#v[2,6,1,0,5,4,3]),
(233,#v[2,6,0,1,5,4,3]),
(127,#v[0,1,2,6,5,4,3]),
(117,#v[0,2,6,1,4,5,3]),
(262,#v[0,1,6,2,4,5,3]),
(530,#v[2,6,1,0,4,5,3]),
(683,#v[2,6,0,1,3,5,4]),
(408,#v[0,1,2,6,4,5,3]),
(114,#v[0,2,6,1,4,5,3]),
(252,#v[0,1,6,2,4,5,3]),
(51,#v[0,1,6,2,4,5,3]),
(522,#v[2,1,6,0,4,5,3]),
(47,#v[5,4,6,3,1,2,0]),
(115,#v[1,6,3,0,5,4,2]),
(682,#v[2,0,6,1,3,4,5]),
(405,#v[0,1,2,6,4,5,3]),
(224,#v[5,3,6,4,0,2,1]),
(259,#v[0,6,1,2,5,4,3]),
(132,#v[0,1,2,6,4,5,3]),
(49,#v[0,6,1,2,5,4,3]),
(392,#v[0,2,6,1,4,5,3]),
(119,#v[0,2,6,1,4,5,3]),
(802,#v[1,0,6,2,3,5,4]),
(301,#v[1,0,6,2,3,5,4]),
(516,#v[2,0,6,1,3,5,4]),
(1001,#v[2,0,6,1,3,5,4]),
(566,#v[2,0,6,1,3,5,4]),
(390,#v[0,6,2,1,5,4,3]),
(112,#v[0,6,2,1,5,4,3]),
(121,#v[1,6,3,0,4,5,2]),
(680,#v[2,0,6,1,3,4,5]),
(402,#v[0,1,2,6,4,5,3]),
(251,#v[0,6,1,2,5,4,3]),
(946,#v[1,0,2,6,3,5,4]),
(1218,#v[2,0,6,1,3,4,5]),
(684,#v[2,0,6,1,3,5,4]),
(713,#v[0,6,1,2,5,4,3]),
(472,#v[1,0,2,6,3,5,4]),
(271,#v[0,6,1,2,4,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 75) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 75 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent075
