module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K310
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 72, 5, 20, 24, 34, 66, 132, 160, 192, 257, 258, 3, 17, 68, 18, 33, 36, 48, 80, 129, 136, 10, 65, 130]
def live : ℕ := 0x3fffffffffffff
def bits : List ℕ := [(recBits% 12 0x1bc1b10b06b029e99d09ca86e86d84c84784583a6b86a76a369f68167d67266f54253853652f52351f51c3fb3ed3e03dd3dc3d53cd28327e27627226c26925a25925525409c09709609108f08e072071070),
  (recBits% 12 0x1ec2eb5eb2eafeace9fe9ce98d13cfecfacf4cf3ce0cdfbc7bc0bb4bb3bb2b9eb9ab2bb21b1bb17b13b0bb0ab059d19c49c09bf86c86986886684e84984384183f6ba6b56b26a167e5415323f13d43d23cf),
  (recBits% 13 0x61430a084bc22e1130888424205ffaff77fb3fc9fdefee7ef3f71facfd37e8bf41f8afc37e13ef5f76fb47d2be71f1cf847bcbde1eeef757ba3db5ed8f697b43b05d50ea77523a65a20d0c68033999c6bc95daaca13ca9de),
  0x0,
  0x0]
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (54 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w5 8 p5 3 1 0 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K310
