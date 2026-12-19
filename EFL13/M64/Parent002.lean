module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent002
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,12),(2,32),(3,0),(4,6),(5,16),(6,32),(7,9),(8,3),(9,5),(10,0),(11,48),(12,16)]
private theorem fromParent : baseCells (EFL66.models 2) = concreteCells := by decide +kernel
private def links : List Link := [
(867,#v[0,2,1,3,4,5,6]),
(326,#v[0,2,1,3,4,5,6]),
(441,#v[0,1,3,2,4,5,6]),
(867,#v[0,2,1,3,5,4,6]),
(941,#v[0,1,3,2,4,5,6]),
(1351,#v[0,2,1,3,4,5,6]),
(861,#v[0,2,1,3,4,5,6]),
(441,#v[0,1,3,2,5,4,6]),
(440,#v[0,1,3,2,4,5,6]),
(867,#v[0,1,2,3,4,5,6]),
(326,#v[0,1,2,3,4,5,6]),
(441,#v[0,3,1,2,4,5,6]),
(867,#v[0,1,2,3,5,4,6]),
(941,#v[0,3,1,2,4,5,6]),
(1351,#v[0,1,2,3,4,5,6]),
(861,#v[0,1,2,3,4,5,6]),
(441,#v[0,3,1,2,5,4,6]),
(440,#v[0,3,1,2,4,5,6]),
(867,#v[0,2,3,1,4,5,6]),
(859,#v[0,1,2,3,6,4,5]),
(867,#v[2,0,1,3,4,5,6]),
(867,#v[2,3,0,1,4,5,6]),
(867,#v[2,0,3,1,4,5,6]),
(1344,#v[0,1,2,3,4,6,5]),
(326,#v[0,2,3,1,4,5,6]),
(441,#v[0,1,2,3,4,5,6]),
(326,#v[2,0,1,3,4,5,6]),
(326,#v[2,3,0,1,4,5,6]),
(326,#v[2,0,3,1,4,5,6]),
(867,#v[0,2,3,1,5,4,6]),
(941,#v[0,1,2,3,4,5,6]),
(1351,#v[0,2,3,1,4,5,6]),
(861,#v[0,2,3,1,4,5,6]),
(867,#v[2,0,1,3,5,4,6]),
(867,#v[2,3,0,1,5,4,6]),
(867,#v[2,0,3,1,5,4,6]),
(1344,#v[0,1,2,3,6,4,5]),
(1351,#v[2,0,1,3,4,5,6]),
(861,#v[2,0,1,3,4,5,6]),
(1351,#v[2,3,0,1,4,5,6]),
(861,#v[2,3,0,1,4,5,6]),
(1351,#v[2,0,3,1,4,5,6]),
(861,#v[2,0,3,1,4,5,6]),
(1343,#v[0,1,2,3,6,4,5]),
(441,#v[0,1,2,3,5,4,6]),
(440,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 2) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 2 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent002
