module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K012
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1f
def bits : List ℕ := [(recBits% 8 0x1f6917a4e13),
  (recBits% 9 0x357a4d1e64cd),
  (recBits% 9 0x394c9e4b1755),
  0x0,
  0x0,
  (recBits% 8 0x1a57b4f4c11),
  (recBits% 9 0x30968a51244d),
  (recBits% 9 0x33186c319c93),
  (recBits% 9 0x341a04d238cf),
  (recBits% 9 0x37dbe51286f7),
  0x58000000000000000000000048000,
  (recBits% 8 0x1a7a695714b),
  (recBits% 8 0x1e0dedda86e),
  (recBits% 9 0x3358d46630d0),
  (recBits% 9 0x390c6562851b)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (5 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w10 p edges 0 1 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K012
