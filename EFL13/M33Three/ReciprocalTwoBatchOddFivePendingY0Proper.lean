module
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Base
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem properAll_0_1 : (win palette 0 1).all (fun z => Slim.proper roots z.1) = true := by decide +kernel
theorem properAll : palette.all (fun z => Slim.proper roots z.1) = true :=
  endAll (n:=1) (by decide +kernel) properAll_0_1

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
