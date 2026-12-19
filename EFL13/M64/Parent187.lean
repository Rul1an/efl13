module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent187
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,4),(1,5),(2,49),(3,2),(4,32),(5,16),(6,32),(7,4),(8,3),(9,8),(10,8),(11,10),(12,16)]
private theorem fromParent : baseCells (EFL66.models 187) = concreteCells := by decide +kernel
private def links : List Link := [
(1358,#v[1,0,4,3,6,5,2]),
(1079,#v[1,3,0,4,6,5,2]),
(1078,#v[1,3,0,6,4,5,2]),
(1293,#v[4,1,2,5,6,3,0]),
(1293,#v[4,1,2,5,3,6,0]),
(1249,#v[3,0,4,2,6,5,1]),
(1124,#v[6,5,3,4,1,2,0]),
(1382,#v[1,6,2,5,4,3,0]),
(1147,#v[4,5,1,3,6,2,0]),
(1203,#v[4,2,1,6,5,3,0]),
(1382,#v[1,6,2,5,3,4,0]),
(1147,#v[4,5,1,3,2,6,0]),
(1203,#v[4,2,1,6,3,5,0]),
(1180,#v[6,2,3,1,4,5,0]),
(1374,#v[2,1,6,4,5,3,0]),
(1374,#v[2,1,6,4,3,5,0]),
(1362,#v[2,0,6,3,4,5,1]),
(1103,#v[6,5,3,4,1,2,0]),
(1400,#v[1,4,6,2,5,3,0]),
(1402,#v[0,2,6,4,5,3,1]),
(1400,#v[1,4,6,2,3,5,0]),
(1402,#v[0,2,6,4,3,5,1]),
(1248,#v[3,0,4,2,6,5,1]),
(1169,#v[6,3,5,4,1,2,0]),
(1250,#v[3,0,5,2,6,4,1]),
(1250,#v[3,0,5,2,4,6,1]),
(1155,#v[6,3,5,4,1,2,0]),
(1136,#v[6,4,5,3,1,2,0]),
(1109,#v[6,4,5,3,1,2,0]),
(1181,#v[6,2,5,1,4,3,0]),
(1181,#v[6,2,5,1,3,4,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 187) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 187 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent187
