module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5.K021
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xffffff
def bits : List ℕ := [(recBits% 11 0x1b1711e1a3fb7f2ca59132063cc6959aa754883906a063fa7e0a79452720480800c),
  (recBits% 11 0x1c3d86ed7d9cb3364ec7d8998f2fa5cc4e8850ea14405807001fe3f47e0c9552a0a),
  (recBits% 11 0x1e0dc077e6fbde5b5769eced8fb1b62ec3c8f8f718e2cc4f88b10cc09712d21c402),
  0x0,
  0x0,
  (recBits% 11 0x1b6d13e26c4c8810bd572ac416821029fe3f47e4a51492845049e93c2764e005807),
  (recBits% 11 0x1c678bf17629c4d6d6da5a8b43682cbd95b1b30a5943e8590a595ab0556aa8fe13f),
  (recBits% 11 0x1e9fd3ba5f49e8dcf39df02dffbe37b6f1de1b4322e44c798eb1ae25c4769ed1441),
  0x0,
  0x0,
  (recBits% 10 0x1c771cacaa1a820c8260480e027fdfb5394851d464f817054130340902002),
  (recBits% 11 0x18650aa12c24840fc59732864cc9191b1f568ac557aad54ca8d07a0129a52ca013a),
  (recBits% 11 0x1b3d2fe5d4b08951121ec3c8730ce1842e85709e024017fafd9f9ab756aaa5542a2),
  (recBits% 11 0x1c8d8ff19624c418770ce18b5566ac8d8c98930e60cbd96d1222344387f0ee1ac07),
  (recBits% 11 0x1e89d0fa073de75ce77eef9de7b5b6a6d1d9fb2b60636c5587f0e5b3b3f662cb4c5)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (24 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 0 2 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5.K021
