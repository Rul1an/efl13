module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12.K102
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x7
def bits : List ℕ := [(recBits% 8 0x1812904),
  (recBits% 8 0x1873837),
  (recBits% 8 0x1b4a068),
  (recBits% 8 0x1c4c374),
  (recBits% 8 0x1f2f0e5),
  0x400008000000020,
  0xa80000000000000000000000000,
  (recBits% 8 0x1a88373),
  (recBits% 8 0x1c0aa88),
  (recBits% 8 0x1dad8b5)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (3 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w12 p edges 1 0 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12.K102
