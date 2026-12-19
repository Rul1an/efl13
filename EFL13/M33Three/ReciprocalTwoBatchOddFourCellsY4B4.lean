module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y4.B4
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [88, 168, 352, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z4 : ℕ × Shade := ((recBits% 11 0x1c859021142182302604406604c05802a3424845029612224408510718230049091120228440840a4120230450880c0150290500941201b02c0500700d), 2)
def d4_0 : Data := ⟨![[(6, 6), (7, 4), (3, 0), (8, 7), (4, 8)], [(4, 0), (5, 6), (6, 1), (7, 3), (3, 4)], [(6, 5), (5, 4), (8, 1), (4, 6), (0, 0)], [(7, 1), (2, 0), (8, 8), (3, 5)]], ![[[192], [264], [20, 264]], [[48], [12, 48], [48, 66]], [[33], [257]], [[5], [6], [12], [130], [132], [264], [12, 65], [12, 257], [12, 258], [130, 264]]]⟩
def d4_1 : Data := ⟨![[(4, 0), (7, 4), (5, 6), (8, 7), (6, 1)], [(3, 0), (4, 8), (7, 3), (5, 4), (6, 6)], [(6, 5), (2, 0), (3, 4), (7, 1), (8, 8)], [(3, 5), (4, 6), (0, 0), (8, 1)]], ![[[192], [48, 192]], [[48], [48, 264]], [[12], [12, 65]], [[3], [5], [9], [12], [17], [18], [33], [257], [264], [3, 12], [5, 18], [5, 264], [9, 18], [12, 17], [17, 264], [33, 264], [65, 264], [130, 264]]]⟩
def d4_2 : Data := ⟨![[(3, 0), (6, 5), (4, 6), (5, 4), (7, 3)], [(8, 7), (4, 0), (6, 1), (5, 6), (3, 4)], [(4, 8), (3, 5), (0, 0), (8, 1), (7, 4)], [(6, 6), (8, 8), (2, 0), (7, 1)]], ![[[48]], [[264], [18, 264]], [[257]], [[6], [12], [65], [68], [130], [132], [192], [264], [6, 192], [12, 65], [65, 130], [65, 132], [130, 264], [132, 257], [132, 258]]]⟩
def d4_3 : Data := ⟨![[(3, 0), (8, 8), (6, 1), (4, 6), (7, 3)], [(5, 4), (7, 1), (6, 5), (2, 0), (4, 8)], [(4, 0), (5, 6), (3, 5), (7, 4), (8, 1)], [(0, 0), (3, 4), (6, 6), (8, 7)]], ![[[264], [68, 264], [192, 264]], [[20], [20, 192]], [[264], [20, 264], [130, 264]], [[3], [9], [10], [17], [65], [66], [192], [257], [264], [5, 264], [9, 192], [10, 65], [17, 66], [17, 264], [33, 264], [65, 264], [68, 257], [130, 264], [132, 257], [192, 257]]]⟩
def k4_0 : Cache := ![(recBits% 11 0x34b294d18a2d4568a50ea1942e85509a0f415e23c2530a5d4b28e51aa2944a8850ea14ac1572ac554a714d298520a39461e63c8788f01702d85a8b415c2b4560ab1542a4540a714c294338660c81742e05b0b415c2b0550800fc1e83c06c0cc190310600b81682104007c0f01d03806c0d01902604808810),(recBits% 11 0x695d2aa514628bd16a2b4528750ca1742a84507a0d415e23c1780a614b29451ca3145a8950ea19429582aa550a694b294524a414628a3d0790b816e2d85a0ae15a2b0550a9150294338660ca1782e85b0b21602b85607e0f41e0350680cc1902f05c0b41102104007c0f01d03806c0d0190260480880f),(recBits% 11 0x1a594a694518a2f4568a50ea1b42e85508a0af11e1bc2782a614b295528a354628b514a2143a8650a560ab9562aa538a694c29051ca30f41e43c05c0b716c2d0570ad1582a0528680cc1902f05b0b415c2b0550800fc1e83c06c0d41a0330640c01782e05a0881082003e0780e01b0340440800f),(recBits% 11 0x1a534a28bd14a1b42e85508a0d415e1bc2782a5d4b28d518a2143a862ae558aa14d29852ca514828c514798f21e23c05b8b61682b0558aa15029c530670cc1902e85c0b61602b8560aa0f81a0330640bc1702d0420780d8190240440800f)]
theorem table4_0 : correct roots z4.1 d4_0 k4_0 = true := by decide +kernel
theorem single4_0 : fast roots z4.1 z4.2 d4_0 k4_0 1 = true := by decide +kernel
def q4_0 := quick z4.1 z4.2 d4_0 k4_0 2
theorem step4_0_0 : (pairRows.take 40).all q4_0 = true := by decide +kernel
theorem step4_0_1 : ((pairRows.drop 40).take 40).all q4_0 = true := by decide +kernel
theorem step4_0_2 : (((pairRows.drop 40).drop 40).take 40).all q4_0 = true := by decide +kernel
theorem step4_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q4_0 = true := by decide +kernel
theorem double4_0 : fast roots z4.1 z4.2 d4_0 k4_0 2 = true := by
  change pairRows.all q4_0 = true
  apply joinRows 40 step4_0_0
  apply joinRows 40 step4_0_1
  apply joinRows 40 step4_0_2
  exact step4_0_3
theorem checked4_0 : check roots z4.1 z4.2 d4_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4_0 single4_0 double4_0
def k4_1 : Cache := ![(recBits% 11 0x696529a514628b515a2943a8650ba1542683d05784f014c297528a3946a8c512a2143a852ae558aa95429a530a514828e518a28f41e63c45c0b51682b8568ab1542a0530a50d019c3305d0b816c2c8570ac0fc1f03d0780d81a0330640c41802f05c0b41102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x34ae95529a3145e8b515a2943a86d0ba1542683d06a0af0de0bc052ea554a28e51aa2d44a8850ca14ab9552a8530a594a29051ca28f41e02e05b0b51682b8560ab1542a4538a614a1a0330640bc1742e05a0b21602b8550800fc1f03d06c0d41a0330620c0170220420800f01d03806c0d0190240440800f),(recBits% 11 0xd2ba534a28bd16a294368650ba1542283505788f09e0a9852ca514728c514a2543a8650a560ab95629c534a594828e5187a0f31e43c4780b816e2d85a0ae15a2b0558a914e298528680ce1902f05c0b61682c8580ae1582a8400780d81a8330640c41802e05a0841001e03a0700d8130240440800f),(recBits% 11 0x34aa8b515a2943285d0aa0d415e1bc2782f014ba96528a3545a8a510a19429572ac554aa14d29852ca514828c514798f21e02dc5b0b51682b4560ab14c294338660c81702d0580aa0f81e8350680cc1802e0420800f81e0380680900f)]
theorem table4_1 : correct roots z4.1 d4_1 k4_1 = true := by decide +kernel
theorem single4_1 : fast roots z4.1 z4.2 d4_1 k4_1 1 = true := by decide +kernel
def q4_1 := quick z4.1 z4.2 d4_1 k4_1 2
theorem step4_1_0 : (pairRows.take 40).all q4_1 = true := by decide +kernel
theorem step4_1_1 : ((pairRows.drop 40).take 40).all q4_1 = true := by decide +kernel
theorem step4_1_2 : (((pairRows.drop 40).drop 40).take 40).all q4_1 = true := by decide +kernel
theorem step4_1_3 : (((pairRows.drop 40).drop 40).drop 40).all q4_1 = true := by decide +kernel
theorem double4_1 : fast roots z4.1 z4.2 d4_1 k4_1 2 = true := by
  change pairRows.all q4_1 = true
  apply joinRows 40 step4_1_0
  apply joinRows 40 step4_1_1
  apply joinRows 40 step4_1_2
  exact step4_1_3
theorem checked4_1 : check roots z4.1 z4.2 d4_1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4_1 single4_1 double4_1
def k4_2 : Cache := ![(recBits% 11 0x34b295d29a3145e8b515a294368650ba1542683d06a0af0de13c052ea554a28d518a2d4428750ca14ab9562a8538a614a292520a39451e23c05c0b616a2d0570ac1542a4538a614a1a0328640bc1742d85a0b21602b0550800fc1f03d06c0d41a0330600bc170220420800f81e03a0700d8190260480800f),(recBits% 11 0x695529a3145e8b515a1d4368650ba1141e833c4786f054c29652aa514728d518a2944a8850ea19429582ae554aa14d296528a494828c5147a0f21e02e05b0b515c2b0558aa152298528670cc1902f05d0b41642c05707e0f41e0350680cc1802f05c0b41102104007c0f01d03806c0d0190260440800f),(recBits% 11 0xd2ca554a28c516a2b4528750ca1742a83505786f09e0bc052ea594aa9451aa2d4528850ca14ac1572ac554aa14d29852ca51492905187a0f31e43c45c0b716c2d45a0ae15a2b0550a914c294338660ca1782e05b0b21602b04007c0f01b0350680c81883005a0881082003e0740e0190260480800f),(recBits% 11 0x34ae95517a294368650aa1141e82bc2782a5545a8a50ea19429572aa534a614b29051c798f21e23c05b8b51682b4560ab15429c530a50ce1943205c0b61682c0570ac1541e83c06a0d0198320600bc1702d0420780e01a03204808810)]
theorem table4_2 : correct roots z4.1 d4_2 k4_2 = true := by decide +kernel
theorem single4_2 : fast roots z4.1 z4.2 d4_2 k4_2 1 = true := by decide +kernel
def q4_2 := quick z4.1 z4.2 d4_2 k4_2 2
theorem step4_2_0 : (pairRows.take 40).all q4_2 = true := by decide +kernel
theorem step4_2_1 : ((pairRows.drop 40).take 40).all q4_2 = true := by decide +kernel
theorem step4_2_2 : (((pairRows.drop 40).drop 40).take 40).all q4_2 = true := by decide +kernel
theorem step4_2_3 : (((pairRows.drop 40).drop 40).drop 40).all q4_2 = true := by decide +kernel
theorem double4_2 : fast roots z4.1 z4.2 d4_2 k4_2 2 = true := by
  change pairRows.all q4_2 = true
  apply joinRows 40 step4_2_0
  apply joinRows 40 step4_2_1
  apply joinRows 40 step4_2_2
  exact step4_2_3
theorem checked4_2 : check roots z4.1 z4.2 d4_2 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4_2 single4_2 double4_2
def k4_3 : Cache := ![(recBits% 11 0x34b295518a2f45a8a50da1942a84d08a0f415e1bc1780a594aa9451aa3145a8850ea19429572aa550a714d296528a494828a3c8788f01702dc5b0b51682b8568ac1562a8548a814c294340660ca1902f05b0b41642b8560aa1001f83d06c0d41a0330600bc170220420800f01d03806c0d0190260440800f),(recBits% 11 0xd2ca574aa94d28a3145a8ad14a1d4368650ba1542684507a0cf11e1bc0530a594a28e518a2944a8850ea14ac1552a8538a694b290518a28f31e43c45c0b616a2b8568ab1522a0538660ca1742e05a0b015c2b0550800f81e03606a0d0198320620c01782e05a0800f81e03a0680c8130240440800f),(recBits% 11 0x1a574a28bd16a2b45286d0ca1742a83d06a0af11e13c1780a614b29451ca3145a8950ea19429582ae558aa95429c530a594a292520a394628a3d0798f21702dc5b0b415c2b4550a814e294340660ca1742e05b0b21602b85607e0f41e03606a0cc190310600b8168220420800f81e03a0700d0190260480880f),(recBits% 11 0xd28a2d4568a50ca1742a83bc1780a5d4aa9451aa3145a8850ea18ab9552a8534a514828c3cc790f11e02d85a8b415a2b0558aa15029c530670cc1902e85c0b61682b85607e0f81e0340640c01782104007c0f01c03606809010)]
theorem table4_3 : correct roots z4.1 d4_3 k4_3 = true := by decide +kernel
theorem single4_3 : fast roots z4.1 z4.2 d4_3 k4_3 1 = true := by decide +kernel
def q4_3 := quick z4.1 z4.2 d4_3 k4_3 2
theorem step4_3_0 : (pairRows.take 40).all q4_3 = true := by decide +kernel
theorem step4_3_1 : ((pairRows.drop 40).take 40).all q4_3 = true := by decide +kernel
theorem step4_3_2 : (((pairRows.drop 40).drop 40).take 40).all q4_3 = true := by decide +kernel
theorem step4_3_3 : (((pairRows.drop 40).drop 40).drop 40).all q4_3 = true := by decide +kernel
theorem double4_3 : fast roots z4.1 z4.2 d4_3 k4_3 2 = true := by
  change pairRows.all q4_3 = true
  apply joinRows 40 step4_3_0
  apply joinRows 40 step4_3_1
  apply joinRows 40 step4_3_2
  exact step4_3_3
theorem checked4_3 : check roots z4.1 z4.2 d4_3 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4_3 single4_3 double4_3
theorem pass4 : certify roots z4.1 z4.2 d4_0 [d4_1, d4_2, d4_3] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked4_0,checked4_1,checked4_2,checked4_3,Bool.and_self]
  · decide +kernel
theorem ready4 : ready (base roots) (OddTwo.Small.colour z4.1) z4.2 := word lab tri pass4
def batch : Palette := [z4]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact ready4
end EFL13M33Three.QuadNine.OddFour.Cells.Y4.B4
