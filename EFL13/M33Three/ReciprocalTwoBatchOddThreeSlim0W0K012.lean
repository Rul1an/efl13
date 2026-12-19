module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0.K012
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1f
def bits : List ℕ := [(recBits% 8 0x1cc69673d34),
  (recBits% 9 0x35997c5d6c92),
  (recBits% 9 0x388bedf2c35d),
  0x0,
  0x0,
  (recBits% 8 0x195946a3e3c),
  (recBits% 8 0x1c9c8b8b793),
  (recBits% 8 0x1eae9e8e7e6),
  (recBits% 9 0x362ae4ba5b2c),
  (recBits% 9 0x38abfd82bf5e),
  (recBits% 8 0x19c6b643621),
  (recBits% 8 0x1b59d9b6d35),
  (recBits% 9 0x3158a2d13e6c),
  (recBits% 9 0x35bad4c2269e),
  (recBits% 9 0x386bb5d6e973)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (5 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w0 p edges 0 1 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0.K012
