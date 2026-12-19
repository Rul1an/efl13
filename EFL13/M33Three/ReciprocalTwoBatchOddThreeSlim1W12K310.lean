module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12.K310
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x7ffffffffff
def bits : List ℕ := [(recBits% 12 0x1a21a1590076374874273e73b73967060a5f95f75d95d85c95c75c635735134f34e32d32b32a32732231b31131024a24924624123b23323205304a03f033032031),
  (recBits% 12 0x1b04afeaf8af5af4ae9ac1ac0a36a23a22a1ba1899298f97390d90b90a9078ec7a77a579f79579279175768167366e6096025f85db5d35d25d05cb5c8321243237),
  (recBits% 12 0x1d8fd7dd7cd7ad78d70ce2ce0cddcdccd7ccfccacc9cc5c42c41c29c26c21c1fc1cb11b01afbafaae7ae2ad2ac3a34a1699098d98c98b9049029018fc7a675a676),
  0x0,
  0x0]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (43 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w12 p edges 3 1 0 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12.K310
