module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K310
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x3ffffffff
def bits : List ℕ := [(recBits% 12 0x180367d5045034ee4ea4d74ce4ca4584554523d83d43cb3c838b38a37937537336636335a35935519519117f06205205105004e),
  (recBits% 12 0x198b98097e9659618c38ad8aa80e80b8078067f876275875474f67c67a66466263b63461f4f74f34e84d44cf4cd45745139238f),
  (recBits% 12 0x1ac1ab9ab8ab3ab1a90a89a88a87a79a76a73a71a6ca69a68a6498d98297296e96295a95294e94d8c28be8b17fb75363762345e),
  0x0,
  0x0]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (34 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 3 1 0 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K310
