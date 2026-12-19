module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K102
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x7
def bits : List ℕ := [0x40000000000000c00,
  0x10000008000004000000000000000000,
  (recBits% 8 0x1a8a059),
  (recBits% 8 0x1ccb895),
  (recBits% 8 0x1f2f0c1),
  0x2000000a00000000000,
  (recBits% 8 0x1855744),
  (recBits% 8 0x194867b),
  (recBits% 8 0x1c4aa9f),
  (recBits% 8 0x1eec2b7)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (3 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w10 p edges 1 0 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K102
