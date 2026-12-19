module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K301B
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1ff
def bits : List ℕ := [(recBits% 9 0x3047e38d58673301c0c05),
  (recBits% 9 0x373af55ead017fb9d5e6a),
  (recBits% 10 0x619715c2705bb6e9785d924),
  (recBits% 10 0x6799d2729c66d93e4b86e14),
  (recBits% 10 0x6cfb3accb1eb0abe97a4e77)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (9 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w15 pB edges 3 0 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K301B
