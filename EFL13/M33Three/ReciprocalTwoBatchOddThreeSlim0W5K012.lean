module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5.K012
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1f
def bits : List ℕ := [(recBits% 8 0x1e4a98d6b41),
  (recBits% 9 0x32f963edca8e),
  (recBits% 9 0x385c1dca9748),
  0x0,
  0x0,
  (recBits% 8 0x1a76c694542),
  (recBits% 8 0x1de8f8c6d6a),
  (recBits% 8 0x1e3dfd6d2a6),
  (recBits% 9 0x3297f3f5c4e1),
  (recBits% 9 0x36ba4d1e5127),
  (recBits% 8 0x1a504030201),
  (recBits% 8 0x1dddc904443),
  (recBits% 9 0x32d7d381a8a8),
  (recBits% 9 0x346a2cae54fc),
  (recBits% 9 0x382b453a9b4c)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (5 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 0 1 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5.K012
