module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent202
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,14),(1,25),(2,32),(3,3),(4,0),(5,5),(6,32),(7,8),(8,0),(9,4),(10,50),(11,0),(12,16)]
private theorem fromParent : baseCells (EFL66.models 202) = concreteCells := by decide +kernel
private def links : List Link := [
(265,#v[0,1,2,3,6,4,5]),
(45,#v[4,6,3,5,1,2,0]),
(763,#v[0,1,2,3,6,4,5]),
(580,#v[0,2,3,6,1,5,4]),
(258,#v[0,1,2,6,5,4,3]),
(143,#v[1,2,0,6,5,4,3]),
(762,#v[0,1,2,6,3,5,4]),
(460,#v[1,2,0,6,4,5,3]),
(231,#v[0,6,2,4,5,3,1]),
(160,#v[2,6,4,1,5,3,0]),
(135,#v[2,6,1,4,5,3,0]),
(48,#v[3,6,4,5,1,2,0]),
(310,#v[0,1,6,3,5,4,2]),
(263,#v[0,1,2,6,3,4,5]),
(777,#v[0,1,2,6,3,4,5]),
(461,#v[1,2,0,6,4,5,3]),
(291,#v[0,1,2,6,3,5,4]),
(163,#v[2,4,6,1,5,3,0]),
(44,#v[5,6,3,4,1,2,0]),
(74,#v[4,6,1,2,5,3,0]),
(46,#v[5,6,4,3,1,2,0]),
(159,#v[1,2,0,6,4,5,3]),
(213,#v[1,6,0,2,4,5,3]),
(597,#v[1,2,0,6,3,5,4]),
(262,#v[1,6,0,3,4,5,2]),
(232,#v[0,6,2,4,3,5,1]),
(117,#v[2,6,0,3,4,5,1]),
(123,#v[6,3,5,2,1,4,0]),
(148,#v[2,6,1,4,3,5,0]),
(486,#v[1,0,6,2,4,5,3]),
(828,#v[0,1,3,6,2,4,5]),
(311,#v[1,0,6,2,4,5,3]),
(488,#v[0,1,3,6,2,5,4]),
(761,#v[0,1,2,6,3,4,5]),
(400,#v[0,2,1,6,3,5,4]),
(251,#v[0,1,2,6,3,4,5]),
(288,#v[0,1,2,6,3,5,4]),
(924,#v[0,2,1,6,3,5,4]),
(764,#v[0,1,2,6,3,4,5]),
(1300,#v[0,1,2,6,3,4,5]),
(796,#v[0,1,2,6,3,5,4]),
(402,#v[0,2,1,6,3,5,4]),
(453,#v[0,2,1,6,3,5,4]),
(169,#v[1,0,6,2,4,5,3]),
(89,#v[6,4,3,1,2,5,0]),
(85,#v[0,2,1,6,3,5,4]),
(129,#v[0,2,1,6,3,5,4])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 202) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 202 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent202
