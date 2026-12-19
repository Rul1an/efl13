module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent048
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,9),(1,26),(2,0),(3,6),(4,52),(5,3),(6,32),(7,8),(8,32),(9,16),(10,5),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 48) = concreteCells := by decide +kernel
private def links : List Link := [
(408,#v[0,1,2,3,4,5,6]),
(320,#v[0,1,2,6,4,5,3]),
(321,#v[0,1,2,6,4,5,3]),
(363,#v[1,0,2,6,3,5,4]),
(855,#v[1,0,2,6,3,5,4]),
(81,#v[0,1,2,3,4,5,6]),
(89,#v[0,1,2,3,4,5,6]),
(73,#v[0,1,2,6,4,5,3]),
(316,#v[1,2,0,4,6,3,5]),
(460,#v[0,1,2,3,4,5,6]),
(834,#v[0,2,1,3,6,4,5]),
(136,#v[0,1,2,3,4,5,6]),
(281,#v[0,1,3,2,6,4,5]),
(424,#v[0,2,3,1,6,5,4]),
(274,#v[0,1,3,2,6,4,5]),
(783,#v[0,1,3,2,6,4,5]),
(528,#v[0,1,2,3,4,5,6]),
(411,#v[0,1,3,2,6,5,4]),
(833,#v[0,1,2,3,6,4,5]),
(529,#v[0,1,2,3,4,5,6]),
(268,#v[1,6,4,0,3,5,2]),
(535,#v[0,1,2,3,4,5,6]),
(1015,#v[0,1,2,3,4,5,6]),
(349,#v[0,1,2,3,6,4,5]),
(312,#v[0,1,2,3,6,4,5]),
(306,#v[1,0,3,2,6,4,5]),
(850,#v[0,1,2,3,6,4,5]),
(330,#v[0,1,2,3,6,4,5]),
(569,#v[2,0,3,1,6,5,4]),
(877,#v[0,1,2,3,6,4,5]),
(298,#v[1,0,3,2,6,4,5]),
(835,#v[0,1,2,3,6,4,5]),
(818,#v[1,0,3,2,6,4,5]),
(1332,#v[0,1,2,3,6,4,5]),
(108,#v[0,2,3,1,6,5,4]),
(46,#v[0,1,3,2,6,4,5]),
(129,#v[4,6,3,1,2,5,0]),
(85,#v[1,6,4,0,3,5,2]),
(78,#v[2,6,5,0,3,4,1]),
(178,#v[0,1,2,3,4,5,6]),
(121,#v[2,6,4,0,3,5,1]),
(58,#v[0,1,2,3,6,4,5]),
(202,#v[2,1,4,0,6,5,3]),
(49,#v[3,5,6,4,1,2,0]),
(201,#v[1,4,6,2,3,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 48) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 48 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent048
