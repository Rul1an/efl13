module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2.K301
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1ff
def bits : List ℕ := [(recBits% 8 0x1fcebba787708070504),
  (recBits% 9 0x3b9b1c964302793b576b6),
  (recBits% 9 0x3f8e0eff7dabb0d824703),
  (recBits% 10 0x68597e5c96a5995e527a1aa),
  (recBits% 10 0x6d7b52d0a8a9fa6e8ea05e9)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (9 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w2 p edges 3 0 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2.K301
