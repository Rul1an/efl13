module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5.K102
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xf
def bits : List ℕ := [0x60000000000000090000000000000,
  (recBits% 8 0x1c9aa8754),
  (recBits% 8 0x1f1b6b3b0),
  (recBits% 9 0x184c11dcb7),
  (recBits% 9 0x19bcd25306),
  0x1000000000000000000000000000e,
  (recBits% 8 0x1a8575536),
  (recBits% 8 0x1cab4ab85),
  (recBits% 8 0x1f2eccbb1),
  (recBits% 9 0x1954220eed)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (4 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 1 0 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5.K102
