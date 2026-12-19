module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K301
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x7f
def bits : List ℕ := [(recBits% 8 0x1aba89b6b1b1a19),
  (recBits% 9 0xcde6ceb74341966f),
  (recBits% 9 0xe2ef15dacd5e4720),
  (recBits% 9 0xf3797c3e06c35b74),
  (recBits% 10 0x6348c22f8aa17785de)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (7 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w10 p edges 3 0 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K301
