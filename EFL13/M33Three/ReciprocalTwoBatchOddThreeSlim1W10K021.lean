module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K021
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x7ffff
def bits : List ℕ := [(recBits% 10 0x7feed7a9d2716a0e7f9de748d5d9755d073dcb6ada249d1f),
  (recBits% 11 0x345a88d0d9c537e694c690f0c215c007fefe9f9b51632c353e22e),
  (recBits% 11 0x37eaf7deebcb78ef0ddeb676cad85abb5369e864e09bd341f8b14),
  0x0,
  0x0,
  (recBits% 10 0x7f9fda85a122c8ae2a89da84b1294a04911c46108410ec3a),
  (recBits% 11 0x346e72ccc93124a4748d9110e2193f87eec618830f61cc2ceb1a4),
  (recBits% 11 0x380b005ffbf97aaf15e0b51696d251da2944a65cca99331e44b52),
  0x0,
  0x0,
  (recBits% 10 0x673769ca6a92d4ad2a4991e128481144410c400fc3e0f43c),
  (recBits% 10 0x756d3748d13139ea388d22975dd474dce6c9b06b1a348920),
  (recBits% 11 0x323e1d43485aff5f93b0758e9dd1b5368cc718ab1246e8c916a28),
  (recBits% 11 0x347a8c5179bb32262c949150da18c2c850fd5da3b2754e958db0c),
  (recBits% 11 0x37f6fc5f5bd379edb5afb5545668cce98930e614c092f0de17bf0)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (19 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w10 p edges 0 2 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10.K021
