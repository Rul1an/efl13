module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent091
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,20),(1,38),(2,18),(3,3),(4,0),(5,8),(6,32),(7,5),(8,0),(9,0),(10,0),(11,56),(12,9)]
private theorem fromParent : baseCells (EFL66.models 91) = concreteCells := by decide +kernel
private def links : List Link := [
(163,#v[0,2,1,3,4,5,6]),
(36,#v[0,6,3,2,5,4,1]),
(29,#v[0,6,1,3,5,4,2]),
(109,#v[0,1,2,3,4,6,5]),
(139,#v[1,0,2,4,3,6,5]),
(470,#v[1,0,2,4,3,6,5]),
(196,#v[2,0,1,4,3,6,5]),
(9,#v[0,1,2,3,4,6,5]),
(36,#v[2,0,1,4,3,6,5]),
(110,#v[0,2,3,1,4,6,5]),
(380,#v[0,1,2,3,4,6,5]),
(83,#v[4,1,2,3,0,6,5]),
(109,#v[0,2,1,3,4,6,5]),
(139,#v[1,2,0,4,3,6,5]),
(163,#v[0,1,2,3,4,5,6]),
(470,#v[1,2,0,4,3,6,5]),
(196,#v[2,1,0,4,3,6,5]),
(9,#v[0,2,1,3,4,6,5]),
(36,#v[0,3,6,2,5,4,1]),
(29,#v[0,1,6,3,5,4,2]),
(36,#v[2,1,0,4,3,6,5]),
(132,#v[4,2,1,3,0,6,5]),
(142,#v[3,2,0,4,1,6,5]),
(472,#v[3,2,0,4,1,6,5]),
(192,#v[3,1,0,4,2,6,5]),
(20,#v[4,2,1,3,0,6,5]),
(185,#v[2,0,1,4,3,6,5]),
(132,#v[4,1,2,3,0,6,5]),
(561,#v[2,0,1,4,3,6,5]),
(142,#v[3,0,2,4,1,6,5]),
(545,#v[2,0,1,4,3,6,5]),
(182,#v[3,0,1,4,2,6,5]),
(472,#v[3,0,2,4,1,6,5]),
(192,#v[3,0,1,4,2,6,5]),
(1028,#v[2,0,1,4,3,6,5]),
(543,#v[2,0,1,4,3,6,5]),
(557,#v[3,0,1,4,2,6,5]),
(20,#v[4,1,2,3,0,6,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 91) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 91 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent091
