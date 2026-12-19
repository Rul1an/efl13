module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0.K102
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xf
def bits : List ℕ := [0x800000000000000003040000000000,
  (recBits% 8 0x1a3a07552),
  (recBits% 8 0x1dfdcb97e),
  (recBits% 9 0x18dc663092),
  (recBits% 9 0x19dcea7131),
  0x400000000001000a000000,
  0x400000002100000000080000000000,
  (recBits% 8 0x1a2917c57),
  (recBits% 8 0x1ddba907f),
  (recBits% 9 0x195ca5e4f0)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (4 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w0 p edges 1 0 2 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0.K102
