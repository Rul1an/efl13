module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2.K012
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1f
def bits : List ℕ := [(recBits% 8 0x1c3a38e8601),
  (recBits% 9 0x34f8d3e5d8c6),
  (recBits% 9 0x392bb5ca9711),
  0x0,
  0x0,
  (recBits% 8 0x18583410402),
  (recBits% 8 0x1a0908f8d43),
  (recBits% 9 0x31c7b3b9d684),
  (recBits% 9 0x352a743e1cc5),
  (recBits% 9 0x394ba5ced763),
  0x40000000240000000000000009,
  (recBits% 8 0x1a4a2826544),
  (recBits% 9 0x31b7bbd58ea1),
  (recBits% 9 0x34d8c44a20c4),
  (recBits% 9 0x393b3d92994a)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (5 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w2 p edges 0 1 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2.K012
