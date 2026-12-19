module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent001
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,12),(2,32),(3,16),(4,6),(5,32),(6,16),(7,9),(8,3),(9,5),(10,0),(11,16),(12,32)]
private theorem fromParent : baseCells (EFL66.models 1) = concreteCells := by decide +kernel
private def links : List Link := [
(865,#v[0,2,1,3,4,5,6]),
(940,#v[0,1,3,2,4,5,6]),
(1345,#v[0,2,1,3,4,5,6]),
(940,#v[0,1,3,2,5,4,6]),
(1345,#v[0,2,1,3,5,4,6]),
(1373,#v[0,1,3,2,4,5,6]),
(865,#v[0,1,2,3,4,5,6]),
(940,#v[0,3,1,2,4,5,6]),
(1345,#v[0,1,2,3,4,5,6]),
(940,#v[0,3,1,2,5,4,6]),
(1345,#v[0,1,2,3,5,4,6]),
(1373,#v[0,3,1,2,4,5,6]),
(865,#v[0,2,3,1,4,5,6]),
(865,#v[2,0,1,3,4,5,6]),
(865,#v[2,3,0,1,4,5,6]),
(865,#v[2,0,3,1,4,5,6]),
(1344,#v[0,1,2,3,4,5,6]),
(940,#v[0,1,2,3,4,5,6]),
(1345,#v[0,2,3,1,4,5,6]),
(1345,#v[2,0,1,3,4,5,6]),
(1345,#v[2,3,0,1,4,5,6]),
(1345,#v[2,0,3,1,4,5,6]),
(940,#v[0,1,2,3,5,4,6]),
(1345,#v[0,2,3,1,5,4,6]),
(1345,#v[2,0,1,3,5,4,6]),
(1345,#v[2,3,0,1,5,4,6]),
(1345,#v[2,0,3,1,5,4,6]),
(1373,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 1) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 1 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent001
