module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0.K301
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1ff
def bits : List ℕ := [(recBits% 9 0x34462300e26e369787c3c),
  (recBits% 9 0x39eb6d2e110662ae16c60),
  (recBits% 10 0x61c7d9f068d6c5ad1f4650b),
  (recBits% 10 0x67a9de769d2217c9a652946),
  (recBits% 10 0x6c2afeb2ab2a2a869f9c26f)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (9 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w0 p edges 3 0 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0.K301
