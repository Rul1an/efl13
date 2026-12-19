module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12.K301
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1ff
def bits : List ℕ := [(recBits% 8 0x1adaba37d7c79780f0e),
  (recBits% 9 0x387c1d6283409f4cd64aa),
  (recBits% 10 0x61c795de665976218657139),
  (recBits% 10 0x64d926439062287a007fd9a),
  (recBits% 10 0x6d7b52d2ab6aca3a8b921fd)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (9 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w12 p edges 3 0 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12.K301
