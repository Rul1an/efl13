module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent064
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,9),(1,14),(2,16),(3,16),(4,18),(5,4),(6,32),(7,8),(8,32),(9,5),(10,32),(11,3),(12,0)]
private theorem fromParent : baseCells (EFL66.models 64) = concreteCells := by decide +kernel
private def links : List Link := [
(944,#v[0,2,1,6,4,5,3]),
(798,#v[0,1,2,6,4,5,3]),
(1301,#v[0,1,2,6,4,5,3]),
(943,#v[0,2,1,6,4,5,3]),
(796,#v[0,1,2,6,5,4,3]),
(1300,#v[0,1,2,6,4,5,3]),
(942,#v[0,2,1,6,4,5,3]),
(1372,#v[0,2,1,6,4,5,3]),
(1298,#v[0,1,2,6,4,5,3]),
(728,#v[0,1,2,3,4,5,6]),
(1282,#v[0,1,2,3,4,5,6]),
(1269,#v[0,1,2,3,4,5,6]),
(1036,#v[2,1,0,6,4,5,3]),
(1029,#v[3,6,0,1,4,5,2]),
(922,#v[1,6,0,3,4,5,2]),
(1411,#v[2,0,1,6,3,5,4]),
(1036,#v[2,1,6,0,4,5,3]),
(798,#v[0,1,6,2,4,5,3]),
(644,#v[0,6,1,2,5,4,3]),
(1220,#v[2,0,6,1,3,5,4]),
(944,#v[0,2,6,1,4,5,3]),
(922,#v[1,6,3,0,4,5,2]),
(1411,#v[2,0,6,1,3,5,4]),
(1301,#v[0,1,6,2,4,5,3]),
(1161,#v[0,6,1,2,4,5,3]),
(684,#v[2,6,0,1,5,4,3]),
(1023,#v[3,6,0,1,4,5,2]),
(1218,#v[2,6,0,1,4,5,3]),
(684,#v[2,6,1,0,5,4,3]),
(796,#v[0,1,6,2,5,4,3]),
(1070,#v[2,6,0,1,5,4,3]),
(943,#v[0,2,6,1,4,5,3]),
(1218,#v[2,6,1,0,4,5,3]),
(1300,#v[0,1,6,2,4,5,3]),
(1019,#v[3,6,0,1,5,4,2]),
(920,#v[1,6,0,3,5,4,2]),
(1409,#v[2,1,0,6,4,5,3]),
(940,#v[0,6,1,2,5,4,3]),
(1394,#v[3,6,0,1,5,4,2]),
(1296,#v[0,6,1,2,5,4,3]),
(942,#v[0,2,6,1,4,5,3]),
(920,#v[1,6,3,0,5,4,2]),
(1409,#v[2,1,6,0,4,5,3]),
(1298,#v[0,1,6,2,4,5,3]),
(1155,#v[0,6,1,2,5,4,3]),
(1372,#v[0,2,6,1,4,5,3]),
(1296,#v[0,6,2,1,5,4,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 64) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 64 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent064
