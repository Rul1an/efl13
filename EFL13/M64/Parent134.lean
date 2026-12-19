module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent134
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,12),(2,32),(3,16),(4,0),(5,32),(6,5),(7,8),(8,16),(9,1),(10,32),(11,22),(12,3)]
private theorem fromParent : baseCells (EFL66.models 134) = concreteCells := by decide +kernel
private def links : List Link := [
(972,#v[2,1,0,3,6,5,4]),
(1392,#v[2,1,0,3,6,5,4]),
(593,#v[0,1,2,3,4,5,6]),
(937,#v[0,2,1,4,6,5,3]),
(1391,#v[2,1,0,3,6,5,4]),
(595,#v[4,6,1,0,3,5,2]),
(936,#v[0,2,3,6,4,5,1]),
(1081,#v[0,1,2,3,4,5,6]),
(1371,#v[0,2,1,4,6,5,3]),
(972,#v[2,0,1,3,6,5,4]),
(1392,#v[2,0,1,3,6,5,4]),
(937,#v[0,1,2,4,6,5,3]),
(593,#v[0,2,1,3,4,5,6]),
(1391,#v[2,0,1,3,6,5,4]),
(936,#v[0,3,2,6,4,5,1]),
(595,#v[0,6,1,4,3,5,2]),
(1371,#v[0,1,2,4,6,5,3]),
(1081,#v[0,2,1,3,4,5,6]),
(1379,#v[2,0,1,3,6,4,5]),
(972,#v[3,0,1,2,6,5,4]),
(999,#v[3,0,1,2,6,5,4]),
(999,#v[2,0,1,3,6,5,4]),
(972,#v[3,1,0,2,6,5,4]),
(1392,#v[3,0,1,2,6,5,4]),
(1408,#v[3,0,1,2,6,5,4]),
(1408,#v[2,0,1,3,6,5,4]),
(1077,#v[0,1,2,3,4,5,6]),
(1392,#v[3,1,0,2,6,5,4]),
(937,#v[4,1,2,0,6,5,3]),
(1035,#v[2,0,1,3,6,5,4]),
(932,#v[4,1,2,0,6,5,3]),
(937,#v[4,2,1,0,6,5,3]),
(932,#v[0,1,2,4,6,5,3]),
(1391,#v[3,0,1,2,6,5,4]),
(1407,#v[3,0,1,2,6,5,4]),
(1407,#v[2,0,1,3,6,5,4]),
(1391,#v[3,1,0,2,6,5,4]),
(936,#v[6,3,2,0,4,5,1]),
(1034,#v[2,0,1,3,6,5,4]),
(936,#v[6,2,3,0,4,5,1]),
(1371,#v[4,1,2,0,6,5,3]),
(1418,#v[2,0,1,3,6,5,4]),
(1368,#v[4,1,2,0,6,5,3]),
(1371,#v[4,2,1,0,6,5,3]),
(1368,#v[0,1,2,4,6,5,3]),
(938,#v[0,1,2,4,6,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 134) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 134 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent134
