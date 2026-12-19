module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K310A
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x7ffffffffff
def bits : List ℕ := [(recBits% 12 0x1a7288f85570a7016f56e76e368567f67e58457f56e4d94cf4c94c84be45b45544c44a44944443435b34934433c3343331fa1e91e61e502602000f009007006005),
  (recBits% 12 0x1be1bdebcabc2b14b05af5a8da78a77a6ea6d9f99ee9eb9ea89088b88387e87a87786286185f85984d7056f86f66ea68a67d67b58158056c56b4cb4ca4c343933a),
  (recBits% 12 0x1d6fd6cd6bd6ad66d60d5fd49ce3ce1ce0cd3cd0cceccacc7cc5c6cc67c53c50c4bc4ac43be5bd6bd4bc7bc4b0daf9af6a88a82a7b9f288e85b85485185084e6fa),
  0x0,
  0x0]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (43 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w15 pA edges 3 1 0 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15.K310A
