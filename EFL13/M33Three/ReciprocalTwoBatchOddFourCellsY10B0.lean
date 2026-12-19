module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y10.B0
open Finset LL NineRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [259, 268, 352, 400]
theorem lab : Stripe3.Listed (base roots) roots := by unfold Stripe3.Listed; decide +kernel
theorem tri : ∀ M ∈ base roots, M.card = 3 := by decide +kernel

def z0 : ℕ × Shade := ((recBits% 11 0x1c85902c0d8086703a06b03504a054022244284502142282488909202204286089211621842062090118228440540a01281a0320600a814), 0)
def d0_0 : Data := ⟨![[(3, 1), (8, 4), (1, 3), (2, 6), (0, 8)], [(0, 4), (8, 7), (4, 3), (6, 2), (5, 6)], [(7, 3), (5, 1), (8, 2), (4, 8), (6, 5)], [(1, 2), (8, 1), (2, 5), (7, 4), (3, 3)]], ![[[5], [5, 24]], [[17], [48], [80]], [[48], [192], [48, 192]], [[10], [132], [10, 129]]]⟩
theorem pass0 : certify roots z0.1 z0.2 d0_0 [] = true := by decide +kernel
theorem ready0 : ready (base roots) (OddTwo.Small.colour z0.1) z0.2 := word lab tri pass0
def z1 : ℕ × Shade := ((recBits% 11 0x1c85906c1c32604a0109a0a41282102942280484891112204248410418228450092122228430840c012c230450880a81402604a0600a814), 1)
def d1_0 : Data := ⟨![[(4, 3), (8, 2), (2, 5), (0, 8), (3, 7)], [(6, 6), (7, 3), (5, 7), (3, 8), (8, 5)], [(8, 7), (0, 4), (1, 6), (2, 2), (6, 0)], [(5, 0), (7, 5), (1, 2), (4, 4), (8, 3)]], ![[[5], [17], [5, 72]], [[40], [40, 80]], [[68], [9, 68], [34, 68]], [[34], [48]]]⟩
theorem pass1 : certify roots z1.1 z1.2 d1_0 [] = true := by decide +kernel
theorem ready1 : ready (base roots) (OddTwo.Small.colour z1.1) z1.2 := word lab tri pass1
def batch : Palette := [z0, z1]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact ready0
  · exact ready1
end EFL13M33Three.QuadNine.OddFour.Cells.Y10.B0
