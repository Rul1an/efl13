module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K012
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xf
def bits : List ℕ := [(recBits% 8 0x190827309),
  (recBits% 9 0x18d3718695),
  (recBits% 9 0x19ecea3f1c),
  0x0,
  0x0,
  0x20000000000000d00000000000,
  (recBits% 8 0x1c1926b64),
  (recBits% 8 0x1ddba9483),
  (recBits% 9 0x18ebc98093),
  (recBits% 9 0x19cc79e0bb),
  0x180000000000000200000000400,
  (recBits% 8 0x197806966),
  (recBits% 8 0x1f3b87271),
  (recBits% 9 0x183c118491),
  (recBits% 9 0x1a1d0a70f1)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (4 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 0 1 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K012
