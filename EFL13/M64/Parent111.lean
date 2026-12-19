module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent111
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,8),(2,4),(3,18),(4,36),(5,9),(6,2),(7,16),(8,32),(9,3),(10,8),(11,16),(12,32)]
private theorem fromParent : baseCells (EFL66.models 111) = concreteCells := by decide +kernel
private def links : List Link := [
(1382,#v[0,3,6,2,4,5,1]),
(1404,#v[0,2,6,3,4,5,1]),
(1384,#v[0,3,6,2,4,5,1]),
(1387,#v[0,3,6,2,5,4,1]),
(1178,#v[6,4,2,5,3,1,0]),
(1361,#v[2,0,6,4,3,5,1]),
(1357,#v[1,0,6,4,3,5,2]),
(1184,#v[6,4,2,5,3,1,0]),
(1293,#v[0,3,1,2,6,5,4]),
(1359,#v[1,6,0,4,5,3,2]),
(1294,#v[4,6,1,2,3,5,0]),
(1240,#v[4,6,1,3,5,2,0]),
(1404,#v[0,6,2,3,5,4,1]),
(1146,#v[0,2,3,1,6,5,4]),
(1147,#v[0,2,3,1,6,5,4]),
(1293,#v[0,1,3,2,5,6,4]),
(1147,#v[0,3,2,1,5,6,4]),
(1382,#v[0,6,3,2,5,4,1]),
(1240,#v[4,1,6,3,2,5,0]),
(1294,#v[4,1,6,2,5,3,0]),
(1133,#v[6,4,5,3,1,2,0]),
(1387,#v[0,6,3,2,4,5,1]),
(1384,#v[0,6,3,2,5,4,1]),
(1374,#v[0,3,1,6,5,4,2]),
(1252,#v[3,4,0,5,6,2,1]),
(1416,#v[0,2,3,6,4,5,1]),
(1412,#v[0,3,2,6,4,5,1]),
(1364,#v[2,4,0,6,5,3,1]),
(1254,#v[4,1,3,6,2,5,0]),
(1254,#v[4,3,1,6,5,2,0]),
(1251,#v[3,6,0,5,4,2,1]),
(1357,#v[1,6,0,4,5,3,2]),
(1361,#v[2,6,0,4,5,3,1]),
(1102,#v[0,1,2,3,4,5,6]),
(1400,#v[0,3,2,6,5,4,1]),
(1374,#v[0,1,3,6,4,5,2]),
(1400,#v[0,2,3,6,4,5,1]),
(1252,#v[3,0,4,5,2,6,1]),
(1178,#v[6,2,4,5,1,3,0]),
(1364,#v[2,0,4,6,3,5,1]),
(1412,#v[0,2,3,6,5,4,1]),
(1401,#v[0,2,3,6,4,5,1]),
(1251,#v[3,0,6,5,2,4,1]),
(1184,#v[6,2,4,5,1,3,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 111) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 111 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent111
