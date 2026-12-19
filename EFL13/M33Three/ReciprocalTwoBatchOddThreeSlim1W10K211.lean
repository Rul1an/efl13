module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K211
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x3ffffffffffffff
def bits : List ℕ := [(recBits% 12 0x1c32c27c13c11c0fb53b44b31b26a30a2e9fb97d96b9507b17a97a87a579a7977967956aa6a569769369259d59959659453153052851551250c50a5075065055045004fe38e3893853843800e00df0d50d00c30c20c00b5),
  (recBits% 12 0x1f9ef8ff8ef86f82edfeddedbea0e0be07deededdebdeade3de2de1ddfddedd9dd3ce8ce0cdfcdccdacc7cb6cb3c39c2ac18c17c14c10b4db39b37b2eb2d9fc97e97897596e96c95294f94c94a7ac7ab6bf6bb69d69c69b),
  (recBits% 13 0x64b324f923490247922b91548a244d22190ec87242d214909c84a42120d905c82640b204901c8023d71598a9c4fe2771387cebe05efef7c7bcbde1eeeee27683b31d90ec775c3ad1d66ea274c3a55d26e8c6edb759964c346132d152f6973),
  0x0,
  0x0,
  (recBits% 12 0x196779e79979378677d6b75a65a159759258e58a57e5755724fc39a39939839538c38137d37b37a37837537336d36a3670e70e60e50e30de0dc0db0da0d90d80d70d60d10cf0ce0ca0c60c40c10bf0be0b90b80b70b60b4),
  (recBits% 12 0x1c3bc1fc04b50b41b1da29a1da1ca1aa17a11a10a07a049fd97a96895894b7a37a279078477a6c66ac6a46965a85a559159058c58358158057b57952f52e52b52652251f51751351151050950339d39439339239136e36c),
  (recBits% 12 0x1e08e02df9df7dd5dd4ce9ce1ccfcceccdcc8cc6cbccbac1ec15c0db3eb3cb34b33b2bb29b28b1fb1ba2ca21a20a19a18a01a009f897496195f95c95194e6ca6c76c56c46c16c06be6b86b56ad6a66a269f698533529527),
  (recBits% 12 0x1fa1f8cf87f80f7ef74f6aef0ee1edaecdecbec5eb1eb0eacea5e9ee9de9ce9ae99e97e8ee8ae83e06dffdf4de4dd7cd9cd1cc5cbfcb1cb0c3ac35c30c2cc09c08b42b23b22b1ea2aa27a23a1b98197f97096595e95a957),
  (recBits% 13 0x64ad24c923c8ea46d22390bc82a40f2068ffc7f63f71f78fac7d23e31718b445762af1568aac5522a114b8a2450a274f9c7b73b9ddb8eb27573aa5d24e8d743ba15d08e817403829c0ae016feb7f1beace766c32e5970c2860eb059824b4f)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (58 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w10 p edges 2 1 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K211
