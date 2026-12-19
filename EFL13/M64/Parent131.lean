module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent131
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,4),(1,5),(2,8),(3,16),(4,50),(5,3),(6,32),(7,4),(8,32),(9,9),(10,16),(11,2),(12,8)]
private theorem fromParent : baseCells (EFL66.models 131) = concreteCells := by decide +kernel
private def links : List Link := [
(1140,#v[4,6,1,2,3,5,0]),
(1139,#v[0,3,1,2,6,5,4]),
(1377,#v[0,6,2,3,4,5,1]),
(1140,#v[4,6,1,2,5,3,0]),
(1292,#v[0,1,2,3,6,5,4]),
(1380,#v[1,6,2,4,3,5,0]),
(1148,#v[4,6,3,5,1,2,0]),
(1388,#v[0,3,2,6,4,5,1]),
(1320,#v[3,0,4,5,2,6,1]),
(1383,#v[0,3,2,6,4,5,1]),
(1380,#v[1,6,2,4,5,3,0]),
(1388,#v[0,3,2,6,5,4,1]),
(1320,#v[3,0,4,5,6,2,1]),
(1406,#v[0,2,3,6,4,5,1]),
(1388,#v[0,3,6,2,4,5,1]),
(1383,#v[0,3,6,2,4,5,1]),
(1388,#v[0,3,6,2,5,4,1]),
(1406,#v[0,2,6,3,4,5,1]),
(1176,#v[3,6,5,4,1,2,0]),
(1410,#v[1,2,6,4,3,5,0]),
(1410,#v[1,2,6,4,5,3,0]),
(1380,#v[1,6,4,2,3,5,0]),
(1148,#v[4,6,5,3,1,2,0]),
(1320,#v[3,0,5,4,2,6,1]),
(1380,#v[1,6,4,2,5,3,0]),
(1320,#v[3,0,5,4,6,2,1]),
(1175,#v[3,6,4,5,1,2,0]),
(1176,#v[3,6,4,5,1,2,0]),
(1221,#v[3,0,4,5,6,1,2]),
(1410,#v[1,2,4,6,3,5,0]),
(1410,#v[1,2,4,6,5,3,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 131) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 131 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent131
