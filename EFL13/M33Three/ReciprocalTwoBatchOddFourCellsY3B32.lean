module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B32
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [76, 131, 352, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z32 : ℕ × Shade := ((recBits% 11 0xe42c83902c158084704a04c0880d0158130150088907942260428849081843045089310c1442804808a0a8148250480640b014), 0)
def d32_0 : Data := ⟨![[(0, 7), (7, 3), (4, 8), (1, 5), (2, 6)], [(7, 2), (6, 3), (0, 1), (4, 5), (3, 7)], [(5, 7), (1, 4), (7, 5), (6, 8), (8, 2)], [(8, 1), (6, 2), (2, 7), (5, 3), (3, 5)]], ![[[5], [20], [20, 66]], [[9], [17], [17, 66]], [[66]], [[40], [40, 260]]]⟩
def k32_0 : Cache := ![(recBits% 11 0xd2ca574a694517a2d4568a50ea1942a84507a0cf0de13c0648c8d91320558aad552a852ea594a194326644c814e29852ca494828e518798f11e0330658ca1923205b8b51682b8560ab1542a4540a714c1f03d8790f019c3205e0b61682c8580ac0d0198320620c01782003e0780d81a),(recBits% 11 0x1a574aa94d28a3145e8b515a2943a86d0ca1542684506a0af11e1bc2648c8d90aab554aa54c29752ca54ca192320534a614a292520a28f41e43c4780cb1943245c0b716c2d45a0ae15a2b0558aa1522a0530a50f41e43c0680cc1902f05b0b41642b0350680cc1903005a0881082003e0740d019),(recBits% 11 0xd2aa534a28bd16a294368650aa1141e83505788f05e0324646c85562ab550a614ba95528650c919029c530a494728c5147a0f31e43c4658ca1922e05b0b515c2b4560a915029c3e07b0f41e43c0680ce198328640bc1742e05a0b015c2b05506c0d41a0320620c01782e05a0841001e03a0700d019),(recBits% 11 0x1a574aa94d18a2f4568750ca1742684507a0cf11e1bc2780c9191321556aa954aa8530a5d4aa9432864cc919029c534a514929051ca28f41e43c4780ca1902e05a8b415c2b0558aa15229c530a50f61e83c8780d01943205e0ba1702d8590b015c2a8350680cc1902f05c0b41102103c0700d019)]
theorem table32_0 : correct roots z32.1 d32_0 k32_0 = true := by decide +kernel
theorem single32_0 : fast roots z32.1 z32.2 d32_0 k32_0 1 = true := by decide +kernel
def q32_0 := quick z32.1 z32.2 d32_0 k32_0 2
theorem step32_0_0 : (pairRows.take 40).all q32_0 = true := by decide +kernel
theorem step32_0_1 : ((pairRows.drop 40).take 40).all q32_0 = true := by decide +kernel
theorem step32_0_2 : (((pairRows.drop 40).drop 40).take 40).all q32_0 = true := by decide +kernel
theorem step32_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q32_0 = true := by decide +kernel
theorem double32_0 : fast roots z32.1 z32.2 d32_0 k32_0 2 = true := by
  change pairRows.all q32_0 = true
  apply joinRows 40 step32_0_0
  apply joinRows 40 step32_0_1
  apply joinRows 40 step32_0_2
  exact step32_0_3
theorem checked32_0 : check roots z32.1 z32.2 d32_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table32_0 single32_0 double32_0
theorem pass32 : certify roots z32.1 z32.2 d32_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked32_0,Bool.and_self]
  · decide +kernel
theorem ready32 : ready (base roots) (OddTwo.Small.colour z32.1) z32.2 := word lab tri pass32
def z33 : ℕ × Shade := ((recBits% 11 0x721641b036020940a81101d813004408450820e2804c89893020c414610c01442844988810a1842584608a1101482804c0900c814), 0)
def d33_0 : Data := ⟨![[(7, 2), (8, 7), (0, 3), (6, 8), (3, 4)], [(5, 4), (3, 8), (2, 5), (6, 2), (1, 7)], [(2, 6), (6, 4), (7, 7), (4, 3), (8, 2)], [(8, 1), (5, 7), (1, 6), (7, 8), (4, 4)]], ![[[257], [24, 257], [136, 257]], [[6], [36], [6, 40]], [[132], [260], [17, 260]], [[18], [34]]]⟩
def k33_0 : Cache := ![(recBits% 11 0x695d2aa5145e8b514a1d4368650aa13415e23c2782c9191b22642aad552a9530a5d4a994324644c814e29852ca514928c5147a0f31e43c4780cb194324640b816c2d45a0ae15a2b0558aa1522a05307b0f41e4340670cc1943205e0b816c2d0590b01541a8330640c01702d0440841001f03a0700d019),(recBits% 11 0x1a594ae95528a3145e8ad0da1742a84d08a0f415e23c1780c9191b22642ab155aaa550a614ba95528650c9191320530a594a29251ca31451e83cc788cc1963285c0b715a2b0558a914e2983e07a0f01a0338650c81742e05a0b015c2b05506a0d0190310600b40f81e03a0700d019),(recBits% 11 0x34ae95529a5145e8b50da1942e85508a0f41a82bc4786f0192323642c81562ab552aa14c295328648c814e29a530a514929051c7a0f21e23c0660cb1943245c0b716c2d4570ad1582ac550a814e2985287a0f21e0340660ca1782e05b0b41642b05506c0d0198320620c01782e05a0841001f03a0700d81a),(recBits% 11 0x34b295d2aa5345e8b515a1d43685d09a0f419e23c2782f0192322640ab1552a9530a594aa94326648c894e29a52ca5149290518a28f31e43c0660cb1902e05b0b415c2b4548a814e2943d87a0f21e0338660ca1902d85a0b015c2a83606a0cc190310600bc1702d0440840f81e03a0700d81a)]
theorem table33_0 : correct roots z33.1 d33_0 k33_0 = true := by decide +kernel
theorem single33_0 : fast roots z33.1 z33.2 d33_0 k33_0 1 = true := by decide +kernel
def q33_0 := quick z33.1 z33.2 d33_0 k33_0 2
theorem step33_0_0 : (pairRows.take 40).all q33_0 = true := by decide +kernel
theorem step33_0_1 : ((pairRows.drop 40).take 40).all q33_0 = true := by decide +kernel
theorem step33_0_2 : (((pairRows.drop 40).drop 40).take 40).all q33_0 = true := by decide +kernel
theorem step33_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q33_0 = true := by decide +kernel
theorem double33_0 : fast roots z33.1 z33.2 d33_0 k33_0 2 = true := by
  change pairRows.all q33_0 = true
  apply joinRows 40 step33_0_0
  apply joinRows 40 step33_0_1
  apply joinRows 40 step33_0_2
  exact step33_0_3
theorem checked33_0 : check roots z33.1 z33.2 d33_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table33_0 single33_0 double33_0
theorem pass33 : certify roots z33.1 z33.2 d33_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked33_0,Bool.and_self]
  · decide +kernel
theorem ready33 : ready (base roots) (OddTwo.Small.colour z33.1) z33.2 := word lab tri pass33
def z34 : ℕ × Shade := ((recBits% 11 0x1c8360ac042081502604405808a0940a804448850820f2825009910820a28450092122224420630a41442804a092118150280320600b014), 0)
def d34_0 : Data := ⟨![[(7, 5), (0, 6), (2, 8), (8, 4), (3, 2)], [(8, 8), (0, 7), (4, 5), (5, 4), (6, 6)], [(7, 4), (6, 7), (5, 8), (4, 1), (8, 6)], [(7, 3), (1, 4), (3, 7), (6, 8), (2, 2)]], ![[[5], [136], [5, 264]], [[17]], [[160], [18, 160], [160, 264]], [[6], [6, 24]]]⟩
def k34_0 : Cache := ![(recBits% 11 0xd2aa534a28c515a2943a8650ba1542683d05788f0de13c1648c8d91321556aa94c29752a650c9992322640a714d29852ca514828e5147a0f31e43c4780cb194324640b816e2d0568ac1562a8548a814e2943d8790f01a0338650c81782e85c0b41642b85506a0d01983005e0b41102103e0780e81c),(recBits% 11 0x1a594ae95529a3145e8b515a1d43686509a1141de1bc2782f0192322640aad552a9550a614ba9652aa50c9991320534a614b294520a39451e83c4780cc194324640b616a2d0570ac1562a8548a714a1f03d8790d019c3205d0b61682c85506c0d4198320620c01782d0440841001f03c0740e019),(recBits% 11 0x1a554a694517a2d4568a50da1942a84507a0d415e23c3784c9191aab554aa54c29652a650c919029c530a514929051ca28f41e23c0660cb1923205b8b51682b8568ab1542a4530a50f81e43c0680cc1902e05b0b41642b85606c0d41a0330640c41802f05c0b41102104007c0f01d03806c0d019),(recBits% 11 0x34b295d29a5145e8b515a2943a86d0aa1342283d06788f09e0b24646c85562ab552a5d4b295328648c894e298528a394628a3d0798f21e23c0660cb1922dc5b0b51682b4560aa1522a0538a614a1f03c8780ce1943205e0ba1702d0590b015c2a83606a0c81883005c0b41082003806c0d019)]
theorem table34_0 : correct roots z34.1 d34_0 k34_0 = true := by decide +kernel
theorem single34_0 : fast roots z34.1 z34.2 d34_0 k34_0 1 = true := by decide +kernel
def q34_0 := quick z34.1 z34.2 d34_0 k34_0 2
theorem step34_0_0 : (pairRows.take 40).all q34_0 = true := by decide +kernel
theorem step34_0_1 : ((pairRows.drop 40).take 40).all q34_0 = true := by decide +kernel
theorem step34_0_2 : (((pairRows.drop 40).drop 40).take 40).all q34_0 = true := by decide +kernel
theorem step34_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q34_0 = true := by decide +kernel
theorem double34_0 : fast roots z34.1 z34.2 d34_0 k34_0 2 = true := by
  change pairRows.all q34_0 = true
  apply joinRows 40 step34_0_0
  apply joinRows 40 step34_0_1
  apply joinRows 40 step34_0_2
  exact step34_0_3
theorem checked34_0 : check roots z34.1 z34.2 d34_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table34_0 single34_0 double34_0
theorem pass34 : certify roots z34.1 z34.2 d34_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked34_0,Bool.and_self]
  · decide +kernel
theorem ready34 : ready (base roots) (OddTwo.Small.colour z34.1) z34.2 := word lab tri pass34
def z35 : ℕ × Shade := ((recBits% 11 0x1c8560e1142082504608409808c05402234248410720d418508a0132262420510a11402444508810a210300510a0128248470520a012816), 1)
def d35_0 : Data := ⟨![[(7, 0), (5, 6), (8, 3), (1, 4), (6, 7)], [(5, 4), (3, 0), (7, 3), (0, 6), (4, 2)], [(6, 3), (2, 8), (0, 5), (8, 6), (3, 4)], [(7, 6), (6, 4), (4, 7), (1, 8), (8, 0)]], ![[], [[9], [33], [48]], [[5], [264], [20, 264]], [[18], [18, 65]]]⟩
def k35_0 : Cache := ![(recBits% 11 0x69652ba534a28bd15a2943a85d0aa1342283505786f09e0b24646c89562ab554aa54c29752ca54c9992322640a614b294520a39461e83cc790cb1943205c0b716c2d0570ac1542a4540a50f81ec3d0790f01a0338650c81782e05a0b21602b8560aa0d8198320620c01782e05a0881001f03a06c0d019),(recBits% 11 0x1a594ae95528a3145e8b515a294368650ba1542683d06a0af0de0bc0648c8d90aac556aa14c29752aa50c9992322640a714d29852ca514928e514798f219832c650b716c2d4570ad1582ac548a60f61e83c0670ca1902e05b0b415c2b05506c0d41902f05a0881082003c0740d81a),(recBits% 11 0x34a694518a2d4528750ca1742a84d06a0af11e1bc2782c9191b22642c8155aaa550a614ba9432864cc894e29a530a59492905187a0f31e43c4780cb194324640b816e2d85a0ae15a2ac550a91502983d87a0f21e0340670cc1782e05b0b41642c05506a0d01983005c0b4110210400780e019),(recBits% 11 0x34ae95529a5145e8ad14a1942e85508a0f41a82bc4786f0992323644c85562aa552a614ba9652a650c999029c530a514828e514798f11e0330658c91902e05b8b616a2d0570ac1562a8548a814e2985287c0f61e43c0680ce1943205e0b61642b05506c0d0198320620c01782e05a0800f81e03a0700d819)]
theorem table35_0 : correct roots z35.1 d35_0 k35_0 = true := by decide +kernel
theorem single35_0 : fast roots z35.1 z35.2 d35_0 k35_0 1 = true := by decide +kernel
def q35_0 := quick z35.1 z35.2 d35_0 k35_0 2
theorem step35_0_0 : (pairRows.take 40).all q35_0 = true := by decide +kernel
theorem step35_0_1 : ((pairRows.drop 40).take 40).all q35_0 = true := by decide +kernel
theorem step35_0_2 : (((pairRows.drop 40).drop 40).take 40).all q35_0 = true := by decide +kernel
theorem step35_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q35_0 = true := by decide +kernel
theorem double35_0 : fast roots z35.1 z35.2 d35_0 k35_0 2 = true := by
  change pairRows.all q35_0 = true
  apply joinRows 40 step35_0_0
  apply joinRows 40 step35_0_1
  apply joinRows 40 step35_0_2
  exact step35_0_3
theorem checked35_0 : check roots z35.1 z35.2 d35_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table35_0 single35_0 double35_0
theorem pass35 : certify roots z35.1 z35.2 d35_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked35_0,Bool.and_self]
  · decide +kernel
theorem ready35 : ready (base roots) (OddTwo.Small.colour z35.1) z35.2 := word lab tri pass35
def batch : Palette := [z32, z33, z34, z35]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready32
  · exact ready33
  · exact ready34
  · exact ready35
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B32
