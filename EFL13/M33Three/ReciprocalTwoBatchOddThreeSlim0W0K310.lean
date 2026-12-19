module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0.K310
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1fffffffffff
def bits : List ℕ := [(recBits% 11 0xf34e61cbb9467bcd364ac858da894ee9d537a5af59ea3c1776ee5d8bae75ae49c8b864808c915a2544687d0e9de3aa750e99ce39a4a49392624a45089912),
  (recBits% 12 0x1c60c52c51c21aadaaca8ea8d9d79d69d59d39d29b99b383c83082c82b72a72667d67767367166c66858458358057c53e5305285245233cd3c43bd3b73a838b3892371db),
  (recBits% 12 0x1de1ddedd8dd5dd2dcbdbddb9d83d7dd77d6ed6bd6ad64d61d5cd22d1bd1ad15d13d08d06d03c5ec59c58c50c4dc4bc3bc37c35ab2ab1aafaaaaa99d49b89b482d72c57f),
  0x0,
  0x0]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (45 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w0 p edges 3 1 0 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0.K310
