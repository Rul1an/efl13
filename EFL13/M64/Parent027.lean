module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent027
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,8),(1,9),(2,32),(3,16),(4,6),(5,32),(6,0),(7,8),(8,5),(9,16),(10,18),(11,3),(12,36)]
private theorem fromParent : baseCells (EFL66.models 27) = concreteCells := by decide +kernel
private def links : List Link := [
(843,#v[0,1,2,3,4,5,6]),
(969,#v[4,6,1,3,5,2,0]),
(1325,#v[1,0,2,4,3,5,6]),
(893,#v[1,0,2,4,3,5,6]),
(892,#v[1,0,2,4,6,5,3]),
(969,#v[1,6,4,2,5,3,0]),
(969,#v[4,1,6,3,2,5,0]),
(1325,#v[1,2,0,4,5,3,6]),
(969,#v[1,4,6,2,3,5,0]),
(893,#v[1,2,0,4,5,3,6]),
(892,#v[1,2,0,4,5,6,3]),
(1366,#v[0,1,2,3,4,5,6]),
(1357,#v[2,0,1,5,3,4,6]),
(1342,#v[0,1,2,3,6,5,4]),
(1357,#v[2,1,0,5,4,3,6]),
(1342,#v[0,2,1,3,5,6,4]),
(894,#v[2,0,1,5,3,4,6]),
(891,#v[1,0,2,4,6,5,3]),
(894,#v[2,1,0,5,4,3,6]),
(892,#v[0,1,2,6,4,5,3]),
(894,#v[0,1,2,3,4,5,6]),
(1342,#v[1,2,0,6,5,3,4]),
(891,#v[0,2,1,6,5,4,3]),
(894,#v[0,2,1,3,5,4,6]),
(1342,#v[1,0,2,6,3,5,4]),
(891,#v[0,1,2,6,4,5,3]),
(1360,#v[0,1,2,3,4,5,6]),
(1323,#v[1,2,0,4,5,3,6]),
(1323,#v[1,0,2,4,3,5,6]),
(830,#v[0,1,2,3,4,5,6]),
(893,#v[0,1,2,3,4,5,6]),
(1325,#v[0,1,2,3,4,5,6]),
(969,#v[6,4,1,5,3,2,0]),
(969,#v[6,1,4,5,2,3,0]),
(1357,#v[0,1,2,3,4,5,6]),
(1357,#v[1,0,2,4,3,5,6]),
(1342,#v[2,1,0,5,6,3,4]),
(1366,#v[1,2,0,4,5,3,6]),
(894,#v[1,0,2,4,3,5,6]),
(1357,#v[0,2,1,3,5,4,6]),
(1366,#v[1,0,2,4,3,5,6]),
(1357,#v[1,2,0,4,5,3,6]),
(1342,#v[2,0,1,5,3,6,4]),
(894,#v[1,2,0,4,5,3,6]),
(1360,#v[1,0,2,4,3,5,6]),
(1323,#v[0,1,2,3,4,5,6]),
(1360,#v[1,2,0,4,5,3,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 27) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 27 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent027
