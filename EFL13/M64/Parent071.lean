module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent071
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,14),(1,16),(2,8),(3,16),(4,9),(5,18),(6,0),(7,0),(8,3),(9,32),(10,32),(11,36),(12,5)]
private theorem fromParent : baseCells (EFL66.models 71) = concreteCells := by decide +kernel
private def links : List Link := [
(901,#v[0,2,1,3,5,4,6]),
(370,#v[0,1,2,3,4,5,6]),
(1365,#v[0,1,2,3,4,5,6]),
(901,#v[0,1,2,3,4,5,6]),
(1004,#v[2,0,6,1,3,5,4]),
(442,#v[0,6,2,1,5,4,3]),
(567,#v[2,6,1,0,5,4,3]),
(566,#v[2,1,6,0,4,5,3]),
(445,#v[0,2,6,1,4,5,3]),
(925,#v[0,1,2,6,4,5,3]),
(454,#v[0,1,2,6,4,5,3]),
(453,#v[0,1,2,6,4,5,3]),
(1409,#v[2,0,1,6,3,4,5]),
(759,#v[0,6,1,2,5,4,3]),
(1013,#v[2,0,1,6,3,4,5]),
(681,#v[2,0,6,1,3,5,4]),
(766,#v[0,1,6,2,4,5,3]),
(287,#v[0,6,1,2,5,4,3]),
(288,#v[0,6,1,2,4,5,3]),
(287,#v[0,1,6,2,4,5,3]),
(1001,#v[2,6,1,0,5,4,3]),
(566,#v[2,6,1,0,5,4,3]),
(564,#v[2,6,1,0,4,5,3]),
(443,#v[0,2,6,1,4,5,3]),
(1403,#v[2,6,0,1,5,3,4]),
(920,#v[0,6,2,1,5,4,3]),
(1004,#v[2,6,0,1,5,3,4]),
(1001,#v[2,1,6,0,4,5,3]),
(920,#v[0,2,6,1,4,5,3]),
(445,#v[0,6,2,1,5,4,3]),
(443,#v[0,6,2,1,5,4,3]),
(442,#v[0,2,6,1,4,5,3]),
(924,#v[0,2,1,6,5,4,3]),
(453,#v[0,2,1,6,5,4,3]),
(452,#v[0,1,2,6,4,5,3]),
(1360,#v[0,1,2,6,4,5,3]),
(925,#v[0,2,1,6,5,4,3]),
(924,#v[0,1,2,6,4,5,3]),
(1217,#v[2,6,0,1,4,3,5]),
(681,#v[2,6,0,1,5,3,4]),
(683,#v[2,6,0,1,4,5,3]),
(761,#v[0,1,6,2,4,5,3]),
(288,#v[0,1,6,2,5,4,3]),
(1261,#v[0,6,1,2,5,4,3]),
(1409,#v[2,1,0,6,4,3,5]),
(1217,#v[2,0,6,1,3,4,5]),
(1261,#v[0,1,6,2,4,5,3]),
(766,#v[0,6,1,2,5,4,3]),
(761,#v[0,6,1,2,5,4,3]),
(759,#v[0,1,6,2,4,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 71) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 71 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent071
