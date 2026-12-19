module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12.K012
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1f
def bits : List ℕ := [(recBits% 8 0x1dbd7b16242),
  (recBits% 9 0x347a0435825b),
  (recBits% 9 0x37fbf5a26119),
  0x0,
  0x0,
  (recBits% 8 0x1b360410807),
  (recBits% 8 0x1e5d9d85f5d),
  (recBits% 9 0x32d8e38d5ead),
  (recBits% 9 0x346a246a18e1),
  (recBits% 9 0x392c05a68b1b),
  0x40000180000000000000240,
  (recBits% 8 0x1c0b2abaa45),
  (recBits% 9 0x30b6d2fd7c5e),
  (recBits% 9 0x32e84b91c4ae),
  (recBits% 9 0x37da14be58c2)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (5 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w12 p edges 0 1 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12.K012
