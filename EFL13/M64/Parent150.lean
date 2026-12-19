module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent150
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,25),(1,38),(2,3),(3,32),(4,5),(5,40),(6,0),(7,20),(8,10),(9,0),(10,16),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 150) = concreteCells := by decide +kernel
private def links : List Link := [
(113,#v[0,1,2,3,4,5,6]),
(177,#v[4,1,6,2,5,0,3]),
(534,#v[2,1,0,4,3,6,5]),
(534,#v[1,2,4,0,6,3,5]),
(177,#v[1,4,2,6,0,5,3]),
(178,#v[4,1,6,2,5,0,3]),
(36,#v[5,1,6,2,4,0,3]),
(38,#v[5,1,6,2,4,0,3]),
(44,#v[1,5,0,6,2,3,4]),
(39,#v[0,1,2,3,4,5,6]),
(36,#v[1,5,2,6,0,4,3]),
(44,#v[5,1,6,0,3,2,4]),
(292,#v[3,1,6,0,4,2,5]),
(178,#v[1,4,2,6,0,5,3]),
(191,#v[3,0,6,2,5,1,4]),
(11,#v[5,6,3,2,4,0,1]),
(20,#v[6,5,2,3,0,4,1]),
(202,#v[1,2,4,0,6,3,5]),
(49,#v[5,6,3,1,4,0,2]),
(533,#v[2,1,0,4,3,6,5]),
(203,#v[1,2,4,0,6,3,5]),
(22,#v[4,6,3,2,5,0,1]),
(20,#v[5,6,3,2,4,0,1]),
(88,#v[2,0,4,1,6,3,5]),
(22,#v[6,4,2,3,0,5,1]),
(173,#v[0,1,2,3,4,5,6]),
(298,#v[3,0,6,1,5,2,4]),
(49,#v[6,5,1,3,0,4,2]),
(11,#v[6,5,2,3,0,4,1]),
(150,#v[0,1,3,2,6,5,4]),
(569,#v[2,0,1,3,4,6,5]),
(202,#v[2,1,0,4,3,6,5]),
(88,#v[0,2,1,4,3,6,5]),
(569,#v[0,2,3,1,6,4,5]),
(298,#v[0,3,1,6,2,5,4]),
(191,#v[0,3,2,6,1,5,4]),
(533,#v[1,2,4,0,6,3,5]),
(1017,#v[1,2,4,0,6,3,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 150) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 150 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent150
