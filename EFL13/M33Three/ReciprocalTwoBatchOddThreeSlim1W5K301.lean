module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K301
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xff
def bits : List ℕ := [(recBits% 9 0x180b41965c2d05c2c15),
  (recBits% 9 0x1c0ca244e772b8daccc),
  (recBits% 9 0x1f2f837db9b949e4704),
  (recBits% 10 0x18e6368d6087898760d74),
  (recBits% 10 0x1a1e859e2769c63c8ca0b)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (8 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 3 0 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K301
