module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent220
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,2),(1,4),(2,8),(3,3),(4,4),(5,8),(6,32),(7,5),(8,2),(9,32),(10,16),(11,16),(12,57)]
private theorem fromParent : baseCells (EFL66.models 220) = concreteCells := by decide +kernel
private def links : List Link := [
(1139,#v[4,1,2,3,6,5,0]),
(1139,#v[4,1,2,6,5,3,0]),
(1139,#v[4,1,2,6,3,5,0]),
(1076,#v[1,0,3,6,4,5,2]),
(1145,#v[4,1,5,2,6,3,0]),
(1383,#v[1,2,6,3,4,5,0]),
(1145,#v[4,1,5,2,3,6,0]),
(1383,#v[1,2,6,4,5,3,0]),
(1145,#v[4,1,5,6,2,3,0]),
(1383,#v[1,2,6,4,3,5,0]),
(1383,#v[1,6,2,3,4,5,0]),
(1145,#v[4,5,1,2,6,3,0]),
(1145,#v[4,5,1,2,3,6,0]),
(1383,#v[1,6,2,4,5,3,0]),
(1383,#v[1,6,2,4,3,5,0]),
(1145,#v[4,5,1,6,2,3,0]),
(1399,#v[1,6,4,2,5,3,0]),
(1399,#v[1,6,4,2,3,5,0]),
(1399,#v[1,4,6,2,5,3,0]),
(1122,#v[6,4,5,1,2,3,0]),
(1399,#v[1,4,6,2,3,5,0]),
(1399,#v[1,6,4,5,2,3,0]),
(1399,#v[1,4,6,5,2,3,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 220) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 220 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent220
