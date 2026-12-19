module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent035
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,6),(2,16),(3,24),(4,32),(5,32),(6,3),(7,4),(8,8),(9,16),(10,2),(11,32),(12,9)]
private theorem fromParent : baseCells (EFL66.models 35) = concreteCells := by decide +kernel
private def links : List Link := [
(1184,#v[0,1,2,3,4,5,6]),
(1363,#v[2,4,6,0,3,5,1]),
(1411,#v[0,2,6,3,4,5,1]),
(1181,#v[0,1,2,3,4,5,6]),
(1218,#v[0,2,1,3,4,5,6]),
(1357,#v[2,5,6,0,3,4,1]),
(1409,#v[0,2,6,3,5,4,1]),
(1415,#v[0,3,6,2,4,5,1]),
(1136,#v[0,1,2,3,4,5,6]),
(1245,#v[4,6,3,1,2,5,0]),
(1161,#v[0,1,2,3,4,5,6]),
(1121,#v[0,1,2,3,4,5,6]),
(1169,#v[0,1,2,3,4,5,6]),
(1155,#v[0,1,2,3,4,5,6]),
(1184,#v[0,2,1,3,4,5,6]),
(1251,#v[1,2,0,4,6,5,3]),
(1247,#v[3,6,5,0,2,4,1]),
(1251,#v[1,0,2,4,6,5,3]),
(1087,#v[0,1,2,3,4,5,6]),
(1411,#v[0,6,2,3,4,5,1]),
(1363,#v[2,6,4,0,3,5,1]),
(1253,#v[3,6,4,0,2,5,1]),
(1353,#v[3,0,1,6,4,5,2]),
(1363,#v[1,3,0,6,4,5,2]),
(1253,#v[3,4,6,0,2,5,1]),
(1363,#v[1,0,3,6,4,5,2]),
(1181,#v[0,2,1,3,4,5,6]),
(1250,#v[1,2,0,4,6,5,3]),
(1250,#v[1,0,2,4,6,5,3]),
(1218,#v[0,1,2,3,4,5,6]),
(1350,#v[3,0,1,6,4,5,2]),
(1409,#v[0,6,2,3,5,4,1]),
(1357,#v[2,6,5,0,3,4,1]),
(1254,#v[1,2,0,4,6,5,3]),
(1348,#v[3,0,1,6,5,4,2]),
(1361,#v[1,3,0,6,5,4,2]),
(1254,#v[1,0,2,4,6,5,3]),
(1361,#v[1,0,3,6,5,4,2]),
(1415,#v[0,6,3,2,4,5,1]),
(1346,#v[2,0,1,6,5,4,3]),
(1345,#v[2,0,1,6,5,4,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 35) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 35 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent035
