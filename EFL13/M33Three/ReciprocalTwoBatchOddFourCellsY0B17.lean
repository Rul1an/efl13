module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y0.B17
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [7, 200, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z17 : ℕ × Shade := ((recBits% 11 0x1d055061142184104a08c0b80b01190b204849050921142082904204304604c011221041c610c01262244408610a18c2804a092120230320600a814825), 4)
def d17_0 : Data := ⟨![[(7, 0), (4, 3), (8, 1), (2, 2), (6, 5)], [(0, 7), (4, 0), (1, 2), (6, 6), (2, 3)], [(5, 2), (8, 5), (3, 1), (7, 8), (6, 0)], [(8, 0), (7, 2), (5, 1), (0, 5)]], ![[[20], [20, 130]], [[18], [18, 260]], [[40], [40, 130], [40, 258]], [[9], [33], [40], [48], [129], [130], [257], [40, 129], [40, 130], [129, 258], [129, 260], [129, 264]]]⟩
def d17_1 : Data := ⟨![[(6, 0), (7, 2), (0, 5), (8, 1), (2, 3)], [(4, 0), (5, 1), (0, 7), (1, 2), (8, 5)], [(2, 2), (8, 0), (7, 8), (3, 1), (6, 5)], [(6, 6), (5, 2), (7, 0), (4, 3)]], ![[[129], [257]], [[18], [48], [9, 48]], [[12], [12, 258]], [[33], [34], [40], [48], [96], [144], [9, 144], [34, 144], [36, 144], [40, 144], [96, 144]]]⟩
def k17_0 : Cache := ![(recBits% 11 0x69652ba534a28c515a2943a86d0ba15426845055a8b4d6929852ca5546a8c516a25442863c6788f09e02ac554aa14d296528a414728c514798f21e0330658ca1922e05b0b51682b8568ac1542a4540a714c2943e07b0f41e0340640bc1742e05a0b21602b85507c0f41e03606a0d0198320620bc1702d),(recBits% 11 0x1a594ae95529a2d4568a50ea1b42e85508a0f4196a2d25a0a5d4b29551ca3545a8a512a2143a863c8788f09562aa550a714b294524a39461e83cc790f019832c650c816e2d85a8b415a2ac550a914e2983e07b0f41e0338660c81782e8590b015c1f83e07a0f01b0330640c41802e),(recBits% 11 0x1a594ae94518a2f45a8a50ea1942a84d08a0f4156a2d25a2b414c29652aa514728c514a25432853c6788f09572ac554aa14d296528a394628a3d0798f21963245c0b616a2b8568ac1562a4540a714c1f03c8780d019c328640bc1742e05b0b41642c0570ac1542003f0780d81a8330640c41802e),(recBits% 11 0x1a574aa94d17a2d45686d0ca1741e832d35a4b414ba96528a31452853c6784f01572ac554aa14d296528a394628a3c4780cb1922dc5a8b415a2ac550a614a1ec3d0790f019c328640ba1702d85a0ae1582a83e07a0f01a8340660c81782d)]
theorem table17_0 : correct roots z17.1 d17_0 k17_0 = true := by decide +kernel
theorem single17_0 : fast roots z17.1 z17.2 d17_0 k17_0 1 = true := by decide +kernel
def q17_0 := quick z17.1 z17.2 d17_0 k17_0 2
theorem step17_0_0 : (pairRows.take 40).all q17_0 = true := by decide +kernel
theorem step17_0_1 : ((pairRows.drop 40).take 40).all q17_0 = true := by decide +kernel
theorem step17_0_2 : (((pairRows.drop 40).drop 40).take 40).all q17_0 = true := by decide +kernel
theorem step17_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q17_0 = true := by decide +kernel
theorem double17_0 : fast roots z17.1 z17.2 d17_0 k17_0 2 = true := by
  change pairRows.all q17_0 = true
  apply joinRows 40 step17_0_0
  apply joinRows 40 step17_0_1
  apply joinRows 40 step17_0_2
  exact step17_0_3
theorem checked17_0 : check roots z17.1 z17.2 d17_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17_0 single17_0 double17_0
def k17_1 : Cache := ![(recBits% 11 0x69652aa534a28b515a2943a8650ba1541a82ad45a6b496829752ca514728d514a25429e43c6788f09572ac554a714c296524a41461e83cc788f019832c650c916e2d85a8b415a2b0558aa1522a0530a50f81ec3d0790f0198328640bc1742e05b0b41642c0560aa0fc1e83c06c0d41a0330640c41802d),(recBits% 11 0x1a574a694517a2d4568a50ca1742a84506a0ab5169ad25a2a614ba95528a3145a8a512a21429e43c6780ac1572ac554aa14e298528a494828c514798f219832c650b816e2d85a0ae1582a8548a814a1f03d87a0f21a0338660bc16c2c8580ac0fc1f03d0780d81a0330640c41702d),(recBits% 11 0x1a594aa94518a2f45a8750da1542684507a0ab5169ad15a0a614ba9551aa2d4528950ca14f19e23c2780ab9562aa530a594a290518a28f31e43c4780cc1943205c0b716a2b8568ac1562a8548a814e2985287c0f21e0340660ca1782e85c0b61682c8580ae1582a83e07a0d81a0330640c41782e),(recBits% 11 0x1a574aa94d28a2f45a8ad0da1942e85507a0d41568a9752aa5146a8b514a21432853c6788ab9562aa534a614b29051ca30f21e032c640b716c2d0560aa15029c3d0790f0198328640b816c2d0570ac1541f83e07a0f01a8340660c01782d)]
theorem table17_1 : correct roots z17.1 d17_1 k17_1 = true := by decide +kernel
theorem single17_1 : fast roots z17.1 z17.2 d17_1 k17_1 1 = true := by decide +kernel
def q17_1 := quick z17.1 z17.2 d17_1 k17_1 2
theorem step17_1_0 : (pairRows.take 40).all q17_1 = true := by decide +kernel
theorem step17_1_1 : ((pairRows.drop 40).take 40).all q17_1 = true := by decide +kernel
theorem step17_1_2 : (((pairRows.drop 40).drop 40).take 40).all q17_1 = true := by decide +kernel
theorem step17_1_3 : (((pairRows.drop 40).drop 40).drop 40).all q17_1 = true := by decide +kernel
theorem double17_1 : fast roots z17.1 z17.2 d17_1 k17_1 2 = true := by
  change pairRows.all q17_1 = true
  apply joinRows 40 step17_1_0
  apply joinRows 40 step17_1_1
  apply joinRows 40 step17_1_2
  exact step17_1_3
theorem checked17_1 : check roots z17.1 z17.2 d17_1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17_1 single17_1 double17_1
theorem pass17 : certify roots z17.1 z17.2 d17_0 [d17_1] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked17_0,checked17_1,Bool.and_self]
  · decide +kernel
theorem ready17 : ready (base roots) (OddTwo.Small.colour z17.1) z17.2 := word lab tri pass17
def batch : Palette := [z17]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact ready17
end EFL13M33Three.QuadNine.OddFour.Cells.Y0.B17
