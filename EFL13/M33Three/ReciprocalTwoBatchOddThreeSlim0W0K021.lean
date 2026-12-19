module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0.K021
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1fffff
def bits : List ℕ := [(recBits% 10 0x7d0f1f01be69da668d731b86c10740d02400ff3488f2388d21c86),
  (recBits% 11 0xdc3b676aa4ac91921225ed3d279ef35e43596a6d31a5b074e09a4da1a4),
  (recBits% 11 0xe7acdb9b335e69c8d9171e61fc27746e35bbb6f6ae7c4f79e124debb57),
  0x0,
  0x0,
  (recBits% 10 0x7d8d73039d26f9b5c9709c06fdbd6eda7425063f0e33688920c7f),
  (recBits% 11 0xdc5b85702df4fe9f73ca77c9792d231ab305608c017fa984d66e8d6101),
  (recBits% 11 0xe77ce799b2764bc8990f2063ec7b8770de18c2f72ae0dbdb793f27d2fe),
  0x0,
  0x0,
  (recBits% 10 0x68f705af4410f43508388e1380df36cd935cd324088210812007e),
  (recBits% 10 0x6f8a5e96a4e759c5c76f9bc6e5b76d5b36c5ae6b5ab694fe390d8),
  (recBits% 11 0xd0091ef45e53586aac097e29e538a694aa94524a3133a664c8984db1a6),
  (recBits% 11 0xdd2b9d736e65c9b6b6b67cc9491af65e734d60cbf57dafa5eebd97aaf4),
  (recBits% 11 0xe76ceb9c728620c3d85ae85cbb91712dd4ff9eb3d279cf19db215e4bc6)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (21 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w0 p edges 0 2 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0.K021
