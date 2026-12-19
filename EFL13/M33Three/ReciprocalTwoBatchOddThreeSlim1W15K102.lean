module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K102
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xf
def bits : List ℕ := [0x40020000010000000000000000008,
  (recBits% 8 0x1c5a68073),
  (recBits% 8 0x1efedc698),
  (recBits% 9 0x183c1a0ac4),
  (recBits% 9 0x19fcfa7925),
  0x900000000006,
  (recBits% 8 0x199644f2e),
  (recBits% 8 0x1c983704e),
  (recBits% 9 0x18dc654882),
  (recBits% 9 0x199cc6611a)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (4 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w15 p edges 1 0 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K102
