module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent224
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,21),(1,26),(2,8),(3,12),(4,0),(5,1),(6,38),(7,16),(8,0),(9,32),(10,3),(11,0),(12,32)]
private theorem fromParent : baseCells (EFL66.models 224) = concreteCells := by decide +kernel
private def links : List Link := [
(580,#v[4,1,2,0,6,5,3]),
(76,#v[5,6,2,0,3,4,1]),
(600,#v[3,1,2,0,6,4,5]),
(227,#v[5,6,0,1,3,2,4]),
(580,#v[0,2,1,4,6,5,3]),
(600,#v[0,2,1,3,6,4,5]),
(227,#v[1,0,6,5,3,2,4]),
(76,#v[0,2,6,5,3,4,1]),
(484,#v[0,1,2,4,6,5,3]),
(481,#v[4,2,1,0,6,5,3]),
(498,#v[5,6,3,0,1,4,2]),
(953,#v[4,2,1,0,6,5,3]),
(483,#v[4,2,1,0,6,5,3]),
(229,#v[4,6,2,0,3,5,1]),
(130,#v[0,2,3,4,6,5,1]),
(156,#v[4,6,3,0,2,5,1]),
(131,#v[0,2,3,4,6,5,1]),
(138,#v[5,6,3,0,2,4,1]),
(139,#v[5,6,3,0,2,4,1]),
(148,#v[4,6,3,0,2,5,1]),
(75,#v[5,6,2,0,3,4,1]),
(229,#v[0,2,6,4,3,5,1]),
(232,#v[1,3,6,4,0,5,2]),
(597,#v[0,1,2,3,6,4,5]),
(231,#v[2,0,6,5,4,1,3]),
(217,#v[6,2,1,4,0,5,3]),
(148,#v[0,3,6,4,2,5,1]),
(75,#v[0,2,6,5,3,4,1]),
(43,#v[5,4,6,3,2,1,0]),
(174,#v[6,3,2,4,0,5,1]),
(41,#v[3,6,2,4,5,0,1]),
(481,#v[0,1,2,4,6,5,3]),
(498,#v[0,3,6,5,1,4,2]),
(953,#v[0,1,2,4,6,5,3]),
(483,#v[0,1,2,4,6,5,3]),
(212,#v[0,1,2,3,6,4,5]),
(594,#v[0,1,2,3,6,4,5]),
(593,#v[0,1,2,3,6,4,5]),
(214,#v[0,1,2,3,6,4,5]),
(232,#v[4,6,3,1,0,5,2]),
(596,#v[0,1,2,3,6,4,5]),
(597,#v[3,2,1,0,6,4,5]),
(1081,#v[0,1,2,3,6,4,5]),
(231,#v[5,6,0,2,4,1,3]),
(138,#v[0,3,6,5,2,4,1]),
(139,#v[0,3,6,5,2,4,1]),
(43,#v[3,6,4,5,2,1,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 224) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 224 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent224
