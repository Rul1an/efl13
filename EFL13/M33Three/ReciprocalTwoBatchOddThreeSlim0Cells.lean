module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0Ready
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1Ready
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W5Ready
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
theorem cellsComplete : CellsOK := by
  change ∀ z ∈ palette, ready (base roots) (colour z.1) z.2
  intro z hz
  simp only [palette,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact W0.free0
  · exact W1.free1
  · exact W1.free2
  · exact W5.free5

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows
