module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent174
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,25),(2,32),(3,22),(4,0),(5,48),(6,5),(7,8),(8,0),(9,0),(10,3),(11,4),(12,32)]
private theorem fromParent : baseCells (EFL66.models 174) = concreteCells := by decide +kernel
private def links : List Link := [
(263,#v[0,1,2,3,6,5,4]),
(172,#v[0,1,6,5,3,4,2]),
(149,#v[1,2,0,4,6,5,3]),
(262,#v[0,1,2,3,6,5,4]),
(487,#v[1,0,6,5,2,4,3]),
(761,#v[0,1,2,3,6,5,4]),
(399,#v[0,2,1,3,6,5,4]),
(174,#v[0,1,6,4,3,5,2]),
(148,#v[1,2,0,4,6,5,3]),
(294,#v[1,0,2,3,6,5,4]),
(190,#v[2,1,0,4,6,5,3]),
(803,#v[1,0,2,3,6,5,4]),
(519,#v[2,0,1,3,6,5,4]),
(294,#v[0,1,3,2,6,5,4]),
(190,#v[1,2,4,0,6,5,3]),
(263,#v[1,0,3,2,6,5,4]),
(393,#v[1,0,3,2,6,5,4]),
(758,#v[0,1,2,3,6,5,4]),
(214,#v[1,2,0,3,6,5,4]),
(393,#v[0,1,2,3,6,5,4]),
(149,#v[2,1,4,0,6,5,3]),
(124,#v[6,2,5,0,3,4,1]),
(120,#v[0,1,2,3,6,5,4]),
(124,#v[2,6,0,5,3,4,1]),
(519,#v[0,2,3,1,6,5,4]),
(803,#v[0,1,3,2,6,5,4]),
(262,#v[1,0,3,2,6,5,4]),
(392,#v[1,0,3,2,6,5,4]),
(757,#v[0,1,2,3,6,4,5]),
(213,#v[1,2,0,3,6,5,4]),
(392,#v[0,1,2,3,6,5,4]),
(399,#v[2,0,3,1,6,5,4]),
(761,#v[1,0,3,2,6,5,4]),
(920,#v[1,0,3,2,6,5,4]),
(286,#v[6,1,5,0,3,4,2]),
(445,#v[0,1,2,3,6,5,4]),
(1296,#v[0,1,2,3,6,5,4]),
(593,#v[1,2,0,3,6,5,4]),
(920,#v[0,1,2,3,6,5,4]),
(286,#v[1,6,0,5,3,4,2]),
(148,#v[2,1,4,0,6,5,3]),
(123,#v[6,2,5,0,3,4,1]),
(119,#v[0,1,2,3,6,5,4]),
(123,#v[2,6,0,5,3,4,1]),
(133,#v[6,2,4,0,3,5,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 174) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 174 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent174
