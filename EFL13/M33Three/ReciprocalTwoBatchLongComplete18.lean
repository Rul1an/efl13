module
public import EFL13.M33Three.ReciprocalTwoBatchLongHeadJoin18
public import EFL13.M33Three.ReciprocalTwoBatchLongNeed18
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Row0
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Row1
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Row2
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Row3
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Row4
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Row5
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Row6
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Row7
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Row8
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Pilot18.Bridge
open Finset LL NineRows OrbitRows
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem allNine : ∀ H ∈ HeadMap.heads18.map base, RowBank (base Words.roots) H := by
  intro H hh
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
  simp only [HeadMap.heads18,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bank18.row0
  · exact Bank18.row1
  · exact Bank18.row2
  · exact Bank18.row3
  · exact Bank18.row4
  · exact Bank18.row5
  · exact Bank18.row6
  · exact Bank18.row7
  · exact Bank18.row8

theorem bank18 : Bank (base Words.roots) := viaHeads coverWide allNine
theorem table18 : Table (base Words.roots) := table bank18
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Pilot18.Bridge
