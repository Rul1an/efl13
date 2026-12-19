module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K012
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xf
def bits : List ℕ := [(recBits% 8 0x1a4664f2d),
  (recBits% 9 0x18c41d8c81),
  (recBits% 9 0x199cc648ee),
  0x0,
  0x0,
  0xf,
  (recBits% 8 0x19b714e2c),
  (recBits% 8 0x1cbc98264),
  (recBits% 9 0x18dc1a0a70),
  (recBits% 9 0x19f4f64eec),
  0x40000000030000000800000000000,
  (recBits% 8 0x19a998067),
  (recBits% 8 0x1cac59873),
  (recBits% 9 0x18d3b58ec4),
  (recBits% 9 0x19e4ca32ef)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (4 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w15 p edges 0 1 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K012
