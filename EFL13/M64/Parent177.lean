module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent177
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,16),(2,32),(3,5),(4,1),(5,3),(6,0),(7,0),(8,32),(9,44),(10,22),(11,8),(12,16)]
private theorem fromParent : baseCells (EFL66.models 177) = concreteCells := by decide +kernel
private def links : List Link := [
(497,#v[2,1,0,5,6,3,4]),
(213,#v[0,1,6,4,3,5,2]),
(424,#v[0,2,3,6,4,5,1]),
(973,#v[2,1,0,3,6,4,5]),
(232,#v[1,3,6,4,5,2,0]),
(427,#v[0,2,3,6,5,4,1]),
(974,#v[2,0,1,5,6,4,3]),
(597,#v[0,1,2,3,4,5,6]),
(783,#v[0,1,3,6,5,4,2]),
(1393,#v[2,0,1,3,6,5,4]),
(225,#v[1,0,6,3,2,5,4]),
(431,#v[0,1,2,4,6,5,3]),
(226,#v[2,6,4,5,1,3,0]),
(967,#v[2,0,1,3,6,4,5]),
(299,#v[5,3,6,0,4,2,1]),
(655,#v[1,0,6,3,2,5,4]),
(266,#v[2,0,6,1,3,5,4]),
(947,#v[1,0,2,3,6,5,4]),
(428,#v[0,1,2,4,6,5,3]),
(476,#v[1,0,2,3,6,5,4]),
(664,#v[1,6,0,5,2,4,3]),
(212,#v[0,6,1,5,3,4,2]),
(535,#v[6,1,4,2,3,5,0]),
(1382,#v[2,0,1,3,6,4,5]),
(956,#v[2,0,1,3,6,4,5]),
(982,#v[2,0,1,3,6,5,4]),
(604,#v[1,0,6,2,3,5,4]),
(301,#v[4,3,6,0,5,2,1]),
(915,#v[0,1,2,4,6,5,3]),
(429,#v[0,1,3,4,6,5,2]),
(307,#v[4,3,6,0,5,2,1]),
(588,#v[0,6,2,5,4,3,1]),
(298,#v[5,3,6,0,4,2,1]),
(1392,#v[2,0,1,3,6,4,5]),
(591,#v[0,1,2,3,4,6,5]),
(651,#v[5,3,6,0,4,2,1]),
(300,#v[4,3,6,0,5,2,1]),
(1102,#v[1,0,6,2,3,5,4]),
(714,#v[2,0,6,1,3,5,4]),
(1374,#v[1,0,2,3,6,5,4]),
(912,#v[0,1,2,4,6,5,3]),
(911,#v[0,1,2,4,6,5,3]),
(950,#v[1,0,2,3,6,5,4]),
(437,#v[0,1,3,4,6,5,2]),
(1402,#v[3,0,1,2,6,4,5]),
(600,#v[0,1,2,3,4,5,6]),
(797,#v[6,1,3,0,5,4,2]),
(1383,#v[2,0,1,3,6,4,5]),
(1078,#v[0,1,2,3,4,6,5]),
(1396,#v[2,0,1,3,6,5,4]),
(954,#v[4,1,2,0,5,6,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 177) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 177 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent177
