module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2.K310
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1ffffffffff
def bits : List ℕ := [(recBits% 12 0x18fd8017dc7a779778764864764364054454253c53749d49a49444d44744544043b43935334e34d34734634033f33e23b23a21c21b21702701501400e00d),
  (recBits% 12 0x1b6fac4ac0abbaa6aa4aa3a9ca949109058fe8fb8f98ce8c68c28b27fb7fa7f37f07e17dd7ab7a578e65264e64a54353f5364a34a249949749543f359223),
  (recBits% 12 0x1ceace8ce3ce2cd6cd5cd0c02bf5bf1befbeebe8be2bdcbacbaab99b98b92b91b7bb66b63b60ae2adeac7ab2ab1aafa9fa958c78c48b179d7966656584a1),
  0x0,
  0x0]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (41 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w2 p edges 3 1 0 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2.K310
