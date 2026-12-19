module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1.K102
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xf
def bits : List ℕ := [0x800000000100000000060000,
  (recBits% 8 0x19b98655e),
  (recBits% 8 0x1cfcc9275),
  (recBits% 9 0x184badd0c2),
  (recBits% 9 0x19fcfa7939),
  (recBits% 8 0x19a7d3013),
  (recBits% 8 0x1ce915c3b),
  (recBits% 8 0x1eac17467),
  (recBits% 9 0x18cc298690),
  (recBits% 9 0x19dcda6b18)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (4 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w1 p edges 1 0 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1.K102
