module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent236
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,2),(1,3),(2,16),(3,32),(4,16),(5,12),(6,53),(7,2),(8,8),(9,32),(10,1),(11,8),(12,4)]
private theorem fromParent : baseCells (EFL66.models 236) = concreteCells := by decide +kernel
private def links : List Link := [
(1129,#v[4,1,6,5,2,3,0]),
(1105,#v[4,1,6,3,2,5,0]),
(1131,#v[4,1,5,2,3,6,0]),
(1229,#v[1,2,6,5,3,4,0]),
(1210,#v[4,1,2,5,3,6,0]),
(1105,#v[4,1,6,3,5,2,0]),
(1131,#v[4,1,5,2,6,3,0]),
(1229,#v[1,2,6,5,4,3,0]),
(1210,#v[4,1,2,5,6,3,0]),
(1222,#v[1,2,6,3,4,5,0]),
(1151,#v[3,1,4,2,6,5,0]),
(1238,#v[1,2,4,3,6,5,0]),
(1238,#v[4,3,1,2,6,5,0]),
(1248,#v[1,2,3,4,6,5,0]),
(1110,#v[6,3,4,5,1,2,0]),
(1083,#v[6,2,3,4,1,5,0]),
(1105,#v[6,3,4,1,2,5,0]),
(1260,#v[6,3,1,4,2,5,0]),
(1083,#v[6,2,3,4,5,1,0]),
(1105,#v[6,3,4,1,5,2,0]),
(1260,#v[6,3,1,4,5,2,0]),
(1222,#v[6,3,1,2,4,5,0]),
(1110,#v[4,5,6,3,1,2,0]),
(1129,#v[6,5,4,1,2,3,0]),
(1269,#v[1,4,6,5,2,3,0]),
(1269,#v[6,5,1,4,2,3,0]),
(1260,#v[1,4,6,3,2,5,0]),
(1210,#v[2,5,4,1,3,6,0]),
(1229,#v[6,5,1,2,3,4,0]),
(1365,#v[1,4,2,5,3,6,0]),
(1260,#v[1,4,6,3,5,2,0]),
(1210,#v[2,5,4,1,6,3,0]),
(1229,#v[6,5,1,2,4,3,0]),
(1365,#v[1,4,2,5,6,3,0]),
(1248,#v[3,4,1,2,6,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 236) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 236 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent236
