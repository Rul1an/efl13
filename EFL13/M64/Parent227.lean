module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent227
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,26),(1,38),(2,0),(3,12),(4,0),(5,21),(6,1),(7,3),(8,8),(9,0),(10,48),(11,0),(12,32)]
private theorem fromParent : baseCells (EFL66.models 227) = concreteCells := by decide +kernel
private def links : List Link := [
(212,#v[0,1,6,5,2,3,4]),
(161,#v[0,1,6,5,2,4,3]),
(161,#v[4,2,6,5,1,0,3]),
(16,#v[0,2,6,5,3,4,1]),
(212,#v[0,1,2,3,6,5,4]),
(161,#v[0,1,2,4,6,5,3]),
(161,#v[4,2,1,0,6,5,3]),
(16,#v[0,2,3,4,6,5,1]),
(213,#v[0,1,6,4,2,3,5]),
(160,#v[0,1,6,5,2,4,3]),
(41,#v[4,6,2,3,1,0,5]),
(41,#v[0,1,6,4,2,3,5]),
(160,#v[4,2,6,5,1,0,3]),
(212,#v[5,6,1,0,2,3,4]),
(478,#v[0,1,6,5,2,4,3]),
(213,#v[4,6,1,0,2,3,5]),
(478,#v[5,6,1,0,2,4,3]),
(595,#v[4,6,1,0,2,3,5]),
(213,#v[0,1,2,3,6,4,5]),
(478,#v[5,6,2,4,1,0,3]),
(161,#v[5,6,1,0,2,4,3]),
(161,#v[5,6,2,4,1,0,3]),
(162,#v[0,1,2,4,6,5,3]),
(160,#v[0,1,2,4,6,5,3]),
(162,#v[0,1,6,5,2,4,3]),
(160,#v[5,6,1,0,2,4,3]),
(41,#v[4,6,1,0,2,3,5]),
(160,#v[5,6,2,4,1,0,3]),
(160,#v[4,2,1,0,6,5,3]),
(162,#v[5,6,1,0,2,4,3]),
(14,#v[0,1,6,5,3,4,2]),
(15,#v[0,2,6,5,3,4,1]),
(40,#v[6,0,2,5,3,4,1]),
(14,#v[5,6,3,4,1,0,2]),
(16,#v[5,6,2,0,3,4,1]),
(15,#v[0,2,3,4,6,5,1]),
(17,#v[5,6,2,0,3,4,1]),
(14,#v[5,6,1,0,3,4,2]),
(15,#v[5,6,2,0,3,4,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 227) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 227 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent227
