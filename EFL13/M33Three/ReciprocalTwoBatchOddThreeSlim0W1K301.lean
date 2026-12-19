module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1.K301
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xff
def bits : List ℕ := [(recBits% 9 0x1983ad7276339884a24),
  (recBits% 9 0x1cf66246f9652fcea74),
  (recBits% 9 0x1eb74fa1819bcd1d4cd),
  (recBits% 10 0x18d23185a138419f4d522),
  (recBits% 10 0x19fe7e9e2749c66b66985)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (8 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w1 p edges 3 0 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1.K301
