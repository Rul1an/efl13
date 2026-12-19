module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12.K021
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xffffff
def bits : List ℕ := [(recBits% 11 0x1b6951a27c498810e60f3a26acd459d9db3b0748e69ca3786d0d99b028e5141681f),
  (recBits% 11 0x1c598830ce16c0d55ea8d4b89511e0ec1b831059cd39972ae41aa34c696cdd991bd),
  (recBits% 11 0x1f29e23c3782e6dcb393f21e418730be11c1780ed9555aa753ea7505a053f624441),
  0x0,
  0x0,
  (recBits% 11 0x183f02e04ba6730d61a2b3d678704dd9b929852ca314227e4f49e02a04e0780d018),
  (recBits% 11 0x1c5f8a31161fb536a2d25a3a1d4367d4f98890f607408746e75cdb5a682cfd9f1dc),
  (recBits% 11 0x1f2fe2b99730e5fcb794722d9db1f636c3d8188706605c09806db5b5b5742e84c1c),
  0x0,
  0x0,
  (recBits% 10 0x1d4f4a779d5745c26fdbe6ddb653d4d511404ed380b02b0a4280881d07019),
  (recBits% 11 0x1a0d06609ba5738e49abb5569ed35a3343684ce99cb3666877ce59c83886e0a4139),
  (recBits% 11 0x1b636bad2d0aa094068044e89b12e21c42875055d039f72ee59ca3936bed11981b1),
  (recBits% 11 0x1c5388f0ee15c1d6ced85afb5969ed1556aa552aa4d489fd3e222c3c876e9dd2331),
  (recBits% 11 0x1f2de57c1f2ee57cab926d1da1b3364ec5c5784b07e08c0f80adbda6b4153686391)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (24 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w12 p edges 0 2 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12.K021
