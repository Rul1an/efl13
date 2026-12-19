module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K310
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x7fffffffff
def bits : List ℕ := [(recBits% 12 0x182482081a7806da6b665a52b52952151f51d51b47947747347046b3c93c83c73c63c53c437d36d36536436035b26e26226025e087085084079078),
  (recBits% 12 0x1a73a70a0da0ca019db96b95c95995695495294e94d8a989588983582882281d78d78778377f6d86d16d06b966265d65865764564363f48a47e47d),
  (recBits% 12 0x1c55c4bc44c33c30c25c21c20c1fc1ec0dc0abbabb5bb4baeb99b96a6ea6ba67a66a65a64a009f89dd9d09ce9cd9c796a9578aa88e83682679b795),
  0x0,
  0x0]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (39 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w10 p edges 3 1 0 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K310
