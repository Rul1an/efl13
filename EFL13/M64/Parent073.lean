module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent073
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,18),(1,36),(2,0),(3,0),(4,14),(5,16),(6,0),(7,9),(8,3),(9,5),(10,56),(11,0),(12,32)]
private theorem fromParent : baseCells (EFL66.models 73) = concreteCells := by decide +kernel
private def links : List Link := [
(179,#v[2,6,0,1,4,5,3]),
(12,#v[0,1,2,6,4,5,3]),
(530,#v[2,1,0,6,4,3,5]),
(135,#v[1,2,0,6,5,3,4]),
(81,#v[0,1,6,2,4,5,3]),
(193,#v[2,1,0,6,5,3,4]),
(28,#v[1,2,0,6,5,3,4]),
(22,#v[0,1,6,2,5,4,3]),
(530,#v[2,0,1,6,3,4,5]),
(193,#v[2,0,1,6,3,5,4]),
(135,#v[1,0,2,6,3,5,4]),
(81,#v[0,6,1,2,5,4,3]),
(28,#v[1,0,2,6,3,5,4]),
(22,#v[0,6,1,2,4,5,3]),
(429,#v[0,1,2,3,4,5,6]),
(572,#v[2,0,1,6,3,4,5]),
(1008,#v[2,0,1,6,3,4,5]),
(518,#v[2,0,1,6,3,4,5]),
(456,#v[1,6,0,2,5,3,4]),
(456,#v[1,0,6,2,3,5,4]),
(516,#v[2,0,1,6,3,4,5]),
(572,#v[2,1,0,6,4,3,5]),
(94,#v[0,2,1,3,5,4,6]),
(94,#v[0,1,2,3,4,5,6]),
(141,#v[1,0,2,6,3,5,4]),
(79,#v[0,6,1,2,5,4,3]),
(142,#v[1,0,6,2,3,5,4]),
(176,#v[5,3,4,6,0,1,2]),
(141,#v[1,2,0,6,5,3,4]),
(77,#v[0,6,1,2,5,4,3]),
(142,#v[1,6,0,2,5,3,4]),
(77,#v[0,1,6,2,4,5,3]),
(79,#v[0,1,6,2,4,5,3]),
(37,#v[5,3,4,6,0,1,2]),
(18,#v[0,1,2,6,4,5,3]),
(20,#v[0,6,1,2,5,4,3]),
(20,#v[0,1,6,2,4,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 73) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 73 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent073
