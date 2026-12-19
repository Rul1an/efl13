module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5.K301
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x7ff
def bits : List ℕ := [(recBits% 9 0xdb26d34762612e93490280e06),
  (recBits% 9 0xfe3e3ecf2f4f9d6f9dbb5d499),
  (recBits% 10 0x69da5a90a2a297ddf47bde85c53e),
  (recBits% 10 0x6dfb76d8b32cba7297a3a2a7b9ea),
  (recBits% 10 0x758d3f35ccf30c66deb6acea7a2c)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (11 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 3 0 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5.K301
