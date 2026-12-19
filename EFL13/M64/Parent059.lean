module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent059
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,6),(1,16),(2,0),(3,0),(4,42),(5,4),(6,8),(7,32),(8,25),(9,3),(10,5),(11,16),(12,32)]
private theorem fromParent : baseCells (EFL66.models 59) = concreteCells := by decide +kernel
private def links : List Link := [
(775,#v[0,1,2,3,4,5,6]),
(292,#v[6,3,4,1,2,5,0]),
(261,#v[0,1,2,3,4,5,6]),
(1299,#v[0,1,2,3,4,5,6]),
(797,#v[0,1,2,3,4,5,6]),
(760,#v[0,1,2,3,4,5,6]),
(762,#v[0,1,2,3,4,5,6]),
(271,#v[4,6,3,1,5,2,0]),
(250,#v[0,1,2,3,4,5,6]),
(1242,#v[0,1,2,6,3,4,5]),
(692,#v[0,1,2,6,3,5,4]),
(848,#v[1,2,0,6,4,5,3]),
(691,#v[0,1,2,6,3,4,5]),
(696,#v[0,1,2,6,3,4,5]),
(973,#v[1,0,2,3,5,4,6]),
(760,#v[1,0,2,3,5,4,6]),
(341,#v[1,2,0,6,4,5,3]),
(250,#v[1,0,2,3,5,4,6]),
(322,#v[0,2,1,6,3,5,4]),
(343,#v[1,2,0,6,4,5,3]),
(530,#v[6,1,2,4,3,5,0]),
(236,#v[0,1,2,6,3,4,5]),
(288,#v[6,3,4,1,2,5,0]),
(271,#v[6,4,3,1,2,5,0]),
(495,#v[0,1,2,3,4,5,6]),
(261,#v[1,0,2,3,5,4,6]),
(1222,#v[0,1,2,6,3,4,5]),
(1323,#v[1,2,0,6,4,5,3]),
(1223,#v[0,1,2,6,3,4,5]),
(1242,#v[1,0,2,6,4,3,5]),
(1222,#v[1,0,2,6,4,3,5]),
(1393,#v[0,1,2,3,4,5,6]),
(1299,#v[1,0,2,3,5,4,6]),
(834,#v[1,2,0,6,4,5,3]),
(762,#v[1,0,2,3,5,4,6]),
(891,#v[0,2,1,3,6,5,4]),
(848,#v[2,1,0,6,5,4,3]),
(834,#v[2,1,0,6,5,4,3]),
(683,#v[6,0,2,3,4,5,1]),
(691,#v[1,0,2,6,4,3,5]),
(984,#v[0,1,2,3,4,5,6]),
(797,#v[1,0,2,3,5,4,6]),
(692,#v[1,0,2,6,5,3,4]),
(973,#v[0,1,2,3,4,5,6]),
(775,#v[1,0,2,3,5,4,6]),
(322,#v[2,0,1,6,5,3,4]),
(564,#v[6,1,2,3,4,5,0]),
(341,#v[2,1,0,6,5,4,3]),
(530,#v[1,6,2,4,5,3,0]),
(288,#v[3,6,4,1,5,2,0]),
(292,#v[3,6,4,1,5,2,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 59) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 59 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent059
