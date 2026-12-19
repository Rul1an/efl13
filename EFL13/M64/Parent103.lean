module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent103
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,28),(1,36),(2,0),(3,0),(4,16),(5,9),(6,3),(7,5),(8,18),(9,0),(10,42),(11,0),(12,32)]
private theorem fromParent : baseCells (EFL66.models 103) = concreteCells := by decide +kernel
private def links : List Link := [
(428,#v[0,1,3,2,4,6,5]),
(76,#v[0,6,1,2,5,4,3]),
(92,#v[0,1,3,2,4,6,5]),
(16,#v[0,6,1,2,5,4,3]),
(424,#v[0,1,3,2,4,6,5]),
(108,#v[0,1,3,2,4,6,5]),
(75,#v[0,1,2,6,4,5,3]),
(88,#v[0,4,1,2,6,5,3]),
(97,#v[0,3,2,1,6,5,4]),
(15,#v[0,1,2,6,4,5,3]),
(23,#v[6,1,4,3,0,5,2]),
(14,#v[0,1,2,6,5,4,3]),
(425,#v[0,3,1,2,6,4,5]),
(266,#v[1,0,4,6,2,3,5]),
(535,#v[2,4,0,1,6,3,5]),
(535,#v[2,0,4,1,3,6,5]),
(424,#v[0,3,1,2,6,4,5]),
(936,#v[0,3,1,2,6,4,5]),
(428,#v[0,3,1,2,6,4,5]),
(425,#v[0,1,3,2,4,6,5]),
(84,#v[0,1,2,6,4,5,3]),
(178,#v[2,4,0,1,6,3,5]),
(194,#v[2,0,5,1,3,6,4]),
(92,#v[0,3,1,2,6,4,5]),
(157,#v[1,4,0,2,6,3,5]),
(75,#v[0,2,1,6,5,4,3]),
(84,#v[0,2,1,6,5,4,3]),
(194,#v[2,5,0,1,6,3,4]),
(88,#v[0,1,4,2,5,6,3]),
(76,#v[0,1,6,2,4,5,3]),
(178,#v[2,0,4,1,3,6,5]),
(108,#v[0,3,1,2,6,4,5]),
(19,#v[0,1,2,6,4,5,3]),
(38,#v[6,1,4,5,2,3,0]),
(16,#v[0,1,6,2,4,5,3]),
(38,#v[6,4,1,5,3,2,0]),
(15,#v[0,2,1,6,5,4,3]),
(23,#v[6,4,1,3,5,0,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 103) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 103 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent103
