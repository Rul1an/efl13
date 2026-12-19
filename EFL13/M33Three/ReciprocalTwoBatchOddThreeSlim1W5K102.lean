module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K102
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xf
def bits : List ℕ := [(recBits% 8 0x19281672c),
  (recBits% 8 0x1c1c0ba93),
  (recBits% 8 0x1f2f0ddc3),
  (recBits% 9 0x18f4663107),
  (recBits% 9 0x1a1d06813e),
  0x810000000000000000000000600,
  (recBits% 8 0x1b9837066),
  (recBits% 8 0x1f1979082),
  (recBits% 9 0x18ec6e0896),
  (recBits% 9 0x19ecee7538)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (4 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 1 0 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K102
