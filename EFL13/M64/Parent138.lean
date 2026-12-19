module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent138
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,22),(1,41),(2,0),(3,12),(4,32),(5,0),(6,0),(7,48),(8,5),(9,0),(10,16),(11,3),(12,10)]
private theorem fromParent : baseCells (EFL66.models 138) = concreteCells := by decide +kernel
private def links : List Link := [
(111,#v[0,1,2,3,4,5,6]),
(183,#v[0,2,3,1,4,6,5]),
(542,#v[0,2,3,1,5,6,4]),
(542,#v[2,0,1,3,6,5,4]),
(183,#v[2,0,1,3,6,4,5]),
(146,#v[0,1,3,2,4,6,5]),
(474,#v[1,0,2,3,6,4,5]),
(145,#v[1,0,2,3,6,4,5]),
(146,#v[1,0,2,3,6,4,5]),
(170,#v[0,2,1,3,4,5,6]),
(553,#v[0,2,3,1,4,6,5]),
(146,#v[2,1,3,0,4,6,5]),
(188,#v[2,0,1,3,6,4,5]),
(146,#v[2,3,1,0,4,6,5]),
(146,#v[0,3,1,2,4,6,5]),
(1033,#v[2,0,1,3,6,4,5]),
(552,#v[2,0,1,3,6,4,5]),
(474,#v[3,0,2,1,6,4,5]),
(553,#v[2,0,1,3,6,4,5]),
(474,#v[3,2,0,1,6,4,5]),
(474,#v[1,2,0,3,6,4,5]),
(145,#v[3,0,2,1,6,4,5]),
(145,#v[3,2,0,1,6,4,5]),
(145,#v[1,2,0,3,6,4,5]),
(146,#v[3,0,2,1,6,4,5]),
(170,#v[0,1,2,3,4,5,6]),
(146,#v[3,2,0,1,6,4,5]),
(146,#v[1,2,0,3,6,4,5]),
(5,#v[5,3,6,4,0,2,1]),
(29,#v[6,4,5,2,3,0,1]),
(30,#v[0,2,1,3,4,5,6]),
(29,#v[4,6,2,5,0,3,1]),
(5,#v[6,5,4,3,2,0,1]),
(29,#v[6,5,4,2,3,0,1]),
(5,#v[6,4,5,3,2,0,1]),
(5,#v[5,6,3,4,0,2,1]),
(30,#v[0,1,2,3,4,5,6]),
(29,#v[5,6,2,4,0,3,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 138) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 138 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent138
