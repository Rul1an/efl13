module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent049
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,6),(2,48),(3,8),(4,3),(5,32),(6,16),(7,4),(8,9),(9,2),(10,32),(11,16),(12,8)]
private theorem fromParent : baseCells (EFL66.models 49) = concreteCells := by decide +kernel
private def links : List Link := [
(1180,#v[0,1,2,3,4,5,6]),
(1217,#v[0,2,1,3,4,5,6]),
(1387,#v[1,4,6,2,5,3,0]),
(1387,#v[1,4,6,2,3,5,0]),
(1395,#v[0,3,6,2,4,5,1]),
(1087,#v[6,4,3,5,1,2,0]),
(1409,#v[1,2,6,4,5,3,0]),
(1409,#v[1,2,6,4,3,5,0]),
(1120,#v[0,1,2,3,4,5,6]),
(1100,#v[0,1,2,3,4,5,6]),
(1124,#v[0,1,2,3,4,5,6]),
(1124,#v[0,1,2,3,5,4,6]),
(1090,#v[4,6,3,5,1,2,0]),
(1103,#v[0,1,2,3,4,5,6]),
(1103,#v[0,1,2,3,5,4,6]),
(1180,#v[0,2,1,3,4,5,6]),
(1249,#v[1,2,0,4,6,5,3]),
(1249,#v[1,0,2,4,6,5,3]),
(1217,#v[0,1,2,3,4,5,6]),
(1362,#v[1,3,0,6,4,5,2]),
(1347,#v[2,0,1,4,6,5,3]),
(1362,#v[1,0,3,6,4,5,2]),
(1387,#v[1,6,4,2,5,3,0]),
(1387,#v[1,6,4,2,3,5,0]),
(1395,#v[0,6,3,2,4,5,1]),
(1085,#v[4,6,5,3,1,2,0]),
(1240,#v[0,2,1,3,5,6,4]),
(1240,#v[0,1,2,3,5,6,4]),
(1240,#v[0,2,1,3,6,5,4]),
(1240,#v[0,1,2,3,6,5,4]),
(1352,#v[2,0,1,4,6,5,3]),
(1087,#v[6,3,4,5,1,2,0]),
(1409,#v[1,6,2,4,5,3,0]),
(1409,#v[1,6,2,4,3,5,0]),
(1247,#v[1,2,0,4,6,5,3]),
(1094,#v[0,1,2,6,4,5,3]),
(1247,#v[1,0,2,4,6,5,3]),
(1364,#v[1,3,0,6,5,4,2]),
(1348,#v[2,0,1,4,5,6,3]),
(1364,#v[1,0,3,6,5,4,2]),
(1364,#v[1,3,0,6,4,5,2]),
(1348,#v[2,0,1,4,6,5,3]),
(1364,#v[1,0,3,6,4,5,2]),
(1351,#v[2,0,1,6,4,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 49) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 49 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent049
