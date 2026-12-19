module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2.K102
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xf
def bits : List ℕ := [0x80000000000000050000000000002,
  (recBits% 8 0x19f818052),
  (recBits% 8 0x1e3e0bd82),
  (recBits% 9 0x18fc7a1308),
  (recBits% 9 0x1a0d024722),
  0x500000200000000000000000008,
  (recBits% 8 0x19e71706b),
  (recBits% 8 0x1d8c7be9d),
  (recBits% 9 0x18642db4c5),
  (recBits% 9 0x195ca21cd9)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (4 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w2 p edges 1 0 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2.K102
