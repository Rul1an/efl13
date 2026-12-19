module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent154
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,25),(1,40),(2,0),(3,3),(4,20),(5,4),(6,5),(7,0),(8,50),(9,0),(10,0),(11,32),(12,10)]
private theorem fromParent : baseCells (EFL66.models 154) = concreteCells := by decide +kernel
private def links : List Link := [
(52,#v[3,0,4,1,6,2,5]),
(300,#v[3,0,4,1,6,2,5]),
(190,#v[3,0,5,2,6,1,4]),
(37,#v[3,0,5,2,6,1,4]),
(175,#v[0,5,2,6,1,4,3]),
(135,#v[0,1,3,2,6,4,5]),
(74,#v[1,4,0,6,2,5,3]),
(81,#v[2,0,5,1,6,3,4]),
(400,#v[1,0,4,2,6,3,5]),
(35,#v[0,3,2,1,6,5,4]),
(8,#v[1,6,0,5,3,4,2]),
(48,#v[3,1,4,0,6,2,5]),
(46,#v[1,6,0,5,3,4,2]),
(288,#v[3,1,4,0,6,2,5]),
(126,#v[3,2,5,0,6,1,4]),
(392,#v[2,0,4,1,6,3,5]),
(114,#v[2,0,4,1,6,3,5]),
(160,#v[0,1,3,2,6,4,5]),
(394,#v[2,0,4,1,6,3,5]),
(189,#v[0,2,3,1,6,4,5]),
(116,#v[3,1,5,0,6,2,4]),
(139,#v[0,3,1,6,2,5,4]),
(390,#v[2,0,5,1,6,3,4]),
(136,#v[2,1,5,0,6,3,4]),
(115,#v[3,1,5,0,6,2,4]),
(165,#v[0,1,5,2,6,3,4]),
(517,#v[1,2,4,0,6,3,5]),
(922,#v[2,0,4,1,6,3,5]),
(442,#v[3,1,5,0,6,2,4]),
(498,#v[0,3,2,6,1,5,4]),
(50,#v[5,6,4,1,3,0,2]),
(21,#v[3,2,5,0,6,1,4]),
(26,#v[2,6,1,5,4,3,0]),
(13,#v[5,6,4,2,3,0,1]),
(9,#v[1,4,0,6,2,5,3]),
(11,#v[5,6,4,1,3,0,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 154) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 154 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent154
