module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K301A
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x3ff
def bits : List ℕ := [(recBits% 9 0x630fc7db14e672388241006),
  (recBits% 9 0x73d7dbe51e411d8d40d88c1),
  (recBits% 9 0x7ebeef67ab459fc2e0e8d43),
  (recBits% 10 0x1b02bf9ca719b66c941fd7c9f1),
  (recBits% 10 0x1c7b1dc6f16beef9b8edea428c)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (10 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w15 pA edges 3 0 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K301A
