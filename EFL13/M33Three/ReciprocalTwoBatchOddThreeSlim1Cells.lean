module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2Ready
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5Ready
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10Ready
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12Ready
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15Ready
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
theorem cellsComplete : CellsOK := by
  change ∀ z ∈ palette, ready (base roots) (colour z.1) z.2
  intro z hz
  simp only [palette,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact W2.free2
  · exact W2.free3
  · exact W5.free5
  · exact W10.free10
  · exact W12.free12
  · exact W12.free13
  · exact W15.free15
  · exact W15.free16
  · exact W15.free17

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows
