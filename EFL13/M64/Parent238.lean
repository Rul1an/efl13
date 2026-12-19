module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent238
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,13),(1,16),(2,32),(3,0),(4,1),(5,42),(6,16),(7,0),(8,3),(9,8),(10,32),(11,22),(12,4)]
private theorem fromParent : baseCells (EFL66.models 238) = concreteCells := by decide +kernel
private def links : List Link := [
(211,#v[4,2,6,5,0,3,1]),
(678,#v[2,0,6,4,1,5,3]),
(678,#v[2,0,4,6,5,1,3]),
(1083,#v[1,0,6,3,2,4,5]),
(679,#v[2,0,6,4,1,5,3]),
(403,#v[0,2,6,3,4,5,1]),
(218,#v[3,6,4,5,1,2,0]),
(244,#v[5,6,4,1,3,2,0]),
(244,#v[5,6,1,4,2,3,0]),
(771,#v[0,1,6,3,4,5,2]),
(666,#v[1,0,6,3,2,5,4]),
(1207,#v[1,0,6,3,2,5,4]),
(585,#v[3,6,2,4,0,5,1]),
(598,#v[0,1,6,2,3,5,4]),
(648,#v[5,6,0,3,2,4,1]),
(401,#v[0,2,6,3,4,5,1]),
(470,#v[0,3,6,2,4,5,1]),
(468,#v[0,3,2,6,4,5,1]),
(250,#v[5,6,1,3,2,4,0]),
(229,#v[3,6,4,2,1,5,0]),
(262,#v[3,6,1,4,2,5,0]),
(274,#v[5,6,1,3,2,4,0]),
(771,#v[0,1,3,6,5,4,2]),
(1207,#v[1,0,3,6,5,2,4]),
(585,#v[3,6,4,2,5,0,1]),
(648,#v[5,6,3,0,4,2,1]),
(666,#v[1,0,3,6,5,2,4]),
(598,#v[0,1,2,6,5,3,4]),
(468,#v[0,3,6,2,5,4,1]),
(401,#v[0,2,3,6,5,4,1]),
(470,#v[0,3,2,6,5,4,1]),
(262,#v[3,6,4,1,5,2,0]),
(229,#v[3,6,2,4,5,1,0]),
(250,#v[5,6,3,1,4,2,0]),
(274,#v[5,6,3,1,4,2,0]),
(763,#v[0,1,6,3,4,5,2]),
(1321,#v[0,1,6,2,4,5,3]),
(978,#v[0,3,6,1,4,5,2]),
(763,#v[0,1,3,6,5,4,2]),
(978,#v[0,3,1,6,5,4,2]),
(1075,#v[0,1,6,2,3,4,5]),
(600,#v[0,2,1,6,4,5,3]),
(1073,#v[6,2,0,1,4,5,3]),
(1080,#v[0,1,6,2,3,5,4]),
(1075,#v[0,1,2,6,4,3,5]),
(1080,#v[0,1,2,6,5,3,4]),
(597,#v[6,2,3,1,5,4,0]),
(597,#v[6,2,1,3,4,5,0]),
(600,#v[0,2,6,1,5,4,3]),
(984,#v[6,3,0,1,4,5,2]),
(463,#v[0,3,2,6,5,4,1]),
(463,#v[0,3,6,2,4,5,1]),
(564,#v[0,3,6,1,4,5,2]),
(452,#v[6,3,1,2,4,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 238) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 238 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent238
