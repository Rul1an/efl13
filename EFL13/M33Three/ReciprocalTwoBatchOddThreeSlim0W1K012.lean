module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1.K012
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x3f
def bits : List ℕ := [(recBits% 9 0x666e947230a84b),
  (recBits% 9 0x6bd5d9bb9dc8b2),
  (recBits% 9 0x7bfddedf5b4990),
  0x0,
  0x0,
  (recBits% 8 0x1998f8b561c18),
  (recBits% 8 0x1e6bfbdaf9658),
  (recBits% 9 0x66b3499495d0d9),
  (recBits% 9 0x753a8c7e3b1b8c),
  (recBits% 9 0x7b9d9ec757a3ce),
  (recBits% 8 0x1988a4c1d1b19),
  (recBits% 8 0x1b1b0ae9a554d),
  (recBits% 8 0x1e5dbdad8be9b),
  (recBits% 9 0x6472290c81b8b3),
  (recBits% 9 0x7a1a7d2d726cdd)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (6 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w1 p edges 0 1 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1.K012
