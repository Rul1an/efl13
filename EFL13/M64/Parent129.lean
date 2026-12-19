module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent129
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,9),(2,32),(3,0),(4,16),(5,8),(6,32),(7,3),(8,2),(9,30),(10,32),(11,4),(12,16)]
private theorem fromParent : baseCells (EFL66.models 129) = concreteCells := by decide +kernel
private def links : List Link := [
(1213,#v[0,2,6,3,5,4,1]),
(987,#v[0,2,6,3,4,5,1]),
(1000,#v[0,3,6,2,5,4,1]),
(1000,#v[0,2,6,3,5,4,1]),
(1214,#v[0,2,6,3,4,5,1]),
(1312,#v[0,3,6,1,4,5,2]),
(1312,#v[0,1,6,3,4,5,2]),
(1007,#v[0,3,6,2,4,5,1]),
(1007,#v[0,2,6,3,4,5,1]),
(1022,#v[0,2,6,3,4,5,1]),
(1213,#v[0,2,3,6,5,4,1]),
(987,#v[0,2,3,6,4,5,1]),
(1000,#v[0,2,3,6,5,4,1]),
(1000,#v[0,3,2,6,5,4,1]),
(1214,#v[0,2,3,6,4,5,1]),
(1312,#v[0,1,3,6,4,5,2]),
(1312,#v[0,3,1,6,4,5,2]),
(1007,#v[0,2,3,6,4,5,1]),
(1007,#v[0,3,2,6,4,5,1]),
(1022,#v[0,2,3,6,4,5,1]),
(1123,#v[0,1,2,3,6,4,5]),
(1286,#v[0,2,3,1,6,5,4]),
(1213,#v[0,6,2,3,5,4,1]),
(1286,#v[0,1,2,3,6,5,4]),
(1119,#v[0,1,2,3,4,5,6]),
(1286,#v[0,2,1,3,6,5,4]),
(752,#v[0,2,3,1,6,5,4]),
(987,#v[0,6,2,3,4,5,1]),
(752,#v[0,1,2,3,6,5,4]),
(752,#v[0,2,1,3,6,5,4]),
(1000,#v[0,6,3,2,5,4,1]),
(918,#v[0,1,3,2,6,5,4]),
(918,#v[0,3,1,2,6,5,4]),
(1000,#v[0,6,2,3,5,4,1]),
(918,#v[0,1,2,3,6,5,4]),
(1282,#v[0,2,3,1,6,5,4]),
(1214,#v[0,6,2,3,4,5,1]),
(1282,#v[0,1,2,3,6,5,4]),
(1282,#v[0,2,1,3,6,5,4]),
(1312,#v[0,6,3,1,4,5,2]),
(1368,#v[0,1,3,2,6,5,4]),
(1368,#v[0,3,1,2,6,5,4]),
(1312,#v[0,6,1,3,4,5,2]),
(1368,#v[0,1,2,3,6,5,4]),
(1007,#v[0,6,3,2,4,5,1]),
(917,#v[4,1,6,2,3,5,0]),
(917,#v[4,6,1,2,3,5,0]),
(1007,#v[0,6,2,3,4,5,1]),
(917,#v[4,1,2,6,3,5,0]),
(1022,#v[0,6,2,3,4,5,1]),
(938,#v[0,1,2,3,6,5,4])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 129) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 129 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent129
