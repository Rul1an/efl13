module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2.K021
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1fffff
def bits : List ℕ := [(recBits% 11 0xc16828f89ee2b4556aa1532a45469592aa51468890d211e23a04c0800e),
  (recBits% 11 0xd82af35d6b756b9552824147f8eb1ba09c077caf919fb396708bcdb921),
  (recBits% 11 0xe96d2389b0fe1ec3b85afd5f7bdb7aef25e1bb776ac456a9351e1a31b4),
  0x0,
  0x0,
  (recBits% 11 0xc9f930f9da2b3b66ecd99aab155a97d2d2324628b0dc1aa22c44805809),
  (recBits% 11 0xddfb2561ebfd73ae35c25349d939202043e67bad11a033d668abd3025c),
  (recBits% 11 0xea4d47a8b4f69bd218730de15c277d2f85efbdd75eead6f8fb049f6343),
  0x0,
  0x0,
  (recBits% 10 0x6b3ac2acaaaa08c2296c5ac6a5a54951c469130481103c0601003),
  (recBits% 11 0xc1882303e06beb68eccd572a54b294d2724d45a8a1129ad24648890115),
  (recBits% 11 0xca99452063f47b8f51da3840a80cfbdedb4167cce954a5249e6d8d99a8),
  (recBits% 11 0xde7ba75f6bdd7aaef5daba572ad928e4dc738df031f4be1684cf12f250),
  (recBits% 11 0xea1d41a7f4ee9cd31a5312e19c297f2f9df2bd1762ea585af95b63e477)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (21 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w2 p edges 0 2 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2.K021
