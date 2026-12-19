module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K310B
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xffffffffff
def bits : List ℕ := [(recBits% 12 0x19567c27bb68567066861760b60952552452147c47447046e46a40a4003fe3fd3f93f73e930f30a3012ff2fb2fa1d81d71c41c302602300d006005004),
  (recBits% 12 0x1b11af7af0ae5ae3ad0aceacba46a44a42a3295a94b94694393c93a9397ef7e47e27e17cf7cd7cb7c17b868867f67767166d61460850d4764753041de),
  (recBits% 12 0x1c7cc7bc74c73c71c61c60c01bffbfebfdbf8beebeabe7be5be3be1b8db82b73b6eb68b17b02b00af4ae8addadcadbad9acaa4aa3594e7f67bf7b750c),
  0x0,
  0x0]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (40 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w15 pB edges 3 1 0 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K310B
