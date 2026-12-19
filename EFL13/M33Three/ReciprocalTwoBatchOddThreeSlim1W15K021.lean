module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K021
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1fffff
def bits : List ℕ := [(recBits% 11 0xc2483adb194b20552aa12fa58424684ce9953203ec7c0f41dc39c08004),
  (recBits% 11 0xd64abf5627142683706606c076dedadb533165cc9d922a75409452821e),
  (recBits% 11 0xe8ad0ba133f64ec9391f1e5ffb9571ae2dbfac73ae16c2b82b02db1361),
  0x0,
  0x0,
  (recBits% 11 0xce89bd36e0bb5d5689712ba1c4368690c99933065cca1911da04c01801),
  (recBits% 11 0xdc2b7d59ab2d5dab956a74ce09b536612c0f6e0da5af33265aab55325a),
  (recBits% 11 0xe8bc9b92f22643c859072063fc7b846fedd1b93702b3d5e9c304e09411),
  0x0,
  0x0,
  (recBits% 10 0x6213e8f73acea3a0120440f0380d0300b02809020070180500800),
  (recBits% 10 0x6a59825d966168521383a0d6899f66993648f93d8f53ccf13bce9),
  (recBits% 10 0x771da366d832fcaf25c8f1eaceb0abaa496e529361f85e1583d9b),
  (recBits% 11 0xdceb995a6b042783105a0a40e81902a04c0880d015b1aac4bc9592a24e),
  (recBits% 11 0xe8ed0d9ff2864cc9182f03604b9f72ee1dc1ab739a6c4d7859071b3b65)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (21 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w15 p edges 0 2 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K021
