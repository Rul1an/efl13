module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B0
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z0 : ℕ × Shade := ((recBits% 11 0x6a0ca29410420540980ec45882c344482502182210418828921222404488810a1802904608a110190310540a41402504806c0700c), 0)
def d0_0 : Data := ⟨![[(3, 8), (8, 7), (4, 5), (7, 6), (5, 1)], [(6, 8), (7, 7), (8, 4), (2, 5), (5, 6)], [(4, 6), (1, 4), (3, 2), (6, 5), (8, 3)], [(0, 4), (2, 2), (4, 3), (7, 5), (6, 7)]], ![[[24], [24, 258]], [[36], [96], [36, 257]], [[258]], [[17], [20], [17, 130]]]⟩
def k0_0 : Cache := ![(recBits% 11 0xf84f05e028bd16a2943a8650aa1342283aac554aa54728c516a2943a8650a78cf11e13c05b0b596a2d2534a614b294524a394628a2dc5b0b415a2b0558aa15029c530a50f61e4340670ca1902f05d0b61682c8580aa1001f03d06c0d41a0310600bc170220420800f81d03806c0d0190260480800f),(recBits% 11 0x7c2783f014628ad14a1b42e85509a11419562ab550a3946a8c514a254428750a78cf096c2d65a8b494e29a530a594828e5185b0b415a2b0558aa15029c530a50f81ec3d0790f01a0328640bc1742e05b0b41642c0570aa0f81e83c06c0d41a0320620c01782e05a0881001f03a06c0d0190260440800f),(recBits% 11 0x3e0fc1781f0145e8b515a2943686508a0f41a82aac556aa14728d514a254428750ca14f21e23c05b0b496829c530a514928e5185c0b716c2d45a0ad1582a8548a814c2943e07b0f21a0338660bc1742e0590b015c2b04007e0f41b0350640c01702d0440841001e03a0700d81a03204c0880f),(recBits% 11 0x3e13c1781f014628bd16a2943a86d0ca1742a84d08a0f419562aa552a394628a512a1d431e33c4784b596a2d25a0a694c296528a414728c2dc5b0b415c2b4558aa1522a05387c0f61e43c0680ce1782e85b0b41602b04007e0f81e0350680cc190310600b8110210400780e81c03604c08810)]
theorem table0_0 : correct roots z0.1 d0_0 k0_0 = true := by decide +kernel
theorem single0_0 : fast roots z0.1 z0.2 d0_0 k0_0 1 = true := by decide +kernel
def q0_0 := quick z0.1 z0.2 d0_0 k0_0 2
theorem step0_0_0 : (pairRows.take 40).all q0_0 = true := by decide +kernel
theorem step0_0_1 : ((pairRows.drop 40).take 40).all q0_0 = true := by decide +kernel
theorem step0_0_2 : (((pairRows.drop 40).drop 40).take 40).all q0_0 = true := by decide +kernel
theorem step0_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q0_0 = true := by decide +kernel
theorem double0_0 : fast roots z0.1 z0.2 d0_0 k0_0 2 = true := by
  change pairRows.all q0_0 = true
  apply joinRows 40 step0_0_0
  apply joinRows 40 step0_0_1
  apply joinRows 40 step0_0_2
  exact step0_0_3
theorem checked0_0 : check roots z0.1 z0.2 d0_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table0_0 single0_0 double0_0
theorem pass0 : certify roots z0.1 z0.2 d0_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked0_0,Bool.and_self]
  · decide +kernel
theorem ready0 : ready (base roots) (OddTwo.Small.colour z0.1) z0.2 := word lab tri pass0
def z1 : ℕ × Shade := ((recBits% 11 0x1c0350aa0ca194102a03404626b010520941081902982302600909081242444508810c188308600a4114190300560900c81602a0500680c), 0)
def d1_0 : Data := ⟨![[(4, 8), (2, 3), (6, 5), (3, 6), (7, 4)], [(4, 3), (6, 4), (8, 8), (1, 6), (5, 2)], [(0, 8), (7, 3), (4, 5), (3, 4), (8, 1)], [(8, 7), (2, 1), (7, 5), (6, 3), (5, 8)]], ![[[12], [20], [20, 72]], [[258], [17, 258]], [[9], [257]], [[96], [12, 96]]]⟩
def k1_0 : Cache := ![(recBits% 11 0x7c1f82f03e028c517a2d45286d0ca1742a84d08a0d415552a9550a354628b514a1d432853c878cf09e02d85a4b414e29a52ca5149290518a28b816c2d0570ad1562a8540a714c2943e07a0f219c3305e0ba1702d8590b015c2b0400780d81a0330620bc1702d0440841001e03a0700d8190260480880f),(recBits% 11 0xf83f03e028c517a2b4528750aa1342283505558aad552a9550a394628b514a2543a8650a78cf11e02d65a8b414e298528a494828e5145b0b51682b0558aa15029c5287c0f61e83c8680ce1982f05c0b61602b8560800fc1f03d0780d8198320620c01782e05a0800f81e03a0700d81a03204c08810),(recBits% 11 0x1f07e0bc0517a2d4568a50ca1742a84506558aa95428e51aa3145289510a1cf21e33c4784f016c2d45a4b414d29852ca514929051ca30b816e2d85a8b415c2b4558aa15229c5307c0f21e0340650c81782e85b0b41642c0560800f41e0360680cc1782e0440841001f03c0740e01b03404c09011),(recBits% 11 0x3e13c1f81a3145e8b50ea1b43285d09a11419562ab552aa14728d516a254428650a788f096c2d45a4b414e298528a494728c5145b8b61682b4558aa15029c530a50f81ec3d0790d019c330640bc1742e05b0b41642c0570ac1542003f0780d41a0330640c41802f05a0881082003c0740e01b0260440800f)]
theorem table1_0 : correct roots z1.1 d1_0 k1_0 = true := by decide +kernel
theorem single1_0 : fast roots z1.1 z1.2 d1_0 k1_0 1 = true := by decide +kernel
def q1_0 := quick z1.1 z1.2 d1_0 k1_0 2
theorem step1_0_0 : (pairRows.take 40).all q1_0 = true := by decide +kernel
theorem step1_0_1 : ((pairRows.drop 40).take 40).all q1_0 = true := by decide +kernel
theorem step1_0_2 : (((pairRows.drop 40).drop 40).take 40).all q1_0 = true := by decide +kernel
theorem step1_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q1_0 = true := by decide +kernel
theorem double1_0 : fast roots z1.1 z1.2 d1_0 k1_0 2 = true := by
  change pairRows.all q1_0 = true
  apply joinRows 40 step1_0_0
  apply joinRows 40 step1_0_1
  apply joinRows 40 step1_0_2
  exact step1_0_3
theorem checked1_0 : check roots z1.1 z1.2 d1_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table1_0 single1_0 double1_0
theorem pass1 : certify roots z1.1 z1.2 d1_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked1_0,Bool.and_self]
  · decide +kernel
theorem ready1 : ready (base roots) (OddTwo.Small.colour z1.1) z1.2 := word lab tri pass1
def z2 : ℕ × Shade := ((recBits% 11 0xe02c0328609c0a81101189310584b0560220412821031802424808510620a4104508910c21031852090118228320620a8148280320540a00f), 1)
def d2_0 : Data := ⟨![[(7, 8), (0, 2), (4, 3), (1, 0), (8, 7)], [(6, 2), (3, 5), (5, 4), (7, 0), (2, 7)], [(4, 2), (5, 8), (8, 3), (3, 4), (6, 6)], [(8, 4), (6, 8), (7, 2), (5, 3), (4, 5)]], ![[[3], [130], [65, 130]], [[36], [36, 72]], [[24], [72], [24, 384]], []]⟩
def k2_0 : Cache := ![(recBits% 11 0xf83f05e068bd16a2b43285d0aa1141e82aac556aa954a8e516a25442873c878cf11e13c05b0b59692d0538a614b294520a39451702d85a8b415c2b0558aa1522a0538a50f81ec3c8680ce1943205e0b61682c8580aa1001f83e07a0f01a0330640c41782d0440800f01d03806409811),(recBits% 11 0x7c2782f03e028bd16a2b4528750da1942a84d08a0f41a82aac554aa14728c516a2944a8650a790f19e12d85acb514e29a52ca414728c2d45a0ae15a2ac550a91502943e07b0f41e0338650c81782e85c0b61682c8580ae1582a83f07c0f01a8340640c41782d0420800f81c0360680c8130240440800f),(recBits% 11 0x1f07e07c0518a2f4528750da1742a84d08a0d415562aa552aa14728d516a2944a8750ca14f19e23c05a4b414c296528a414728c5145c0b716c2d0568ac1542a4540a714a1f03d0680cc1942f05d0b816c2c0570ac0f81e83c06c0d0198320620bc1702d0440841001f03a0700d0190260480880f),(recBits% 11 0x1f09e0fc0d18a2f45a86d0ca1742684507a0cab155aa9550a3945a8a512a21431e43c4780b616a2d0538a694c292520a39451702d85a8b415c2b0558aa14e2985287b0f41e0338660ca1742e05b0b41602b8560aa1001f83e07a0f01b0350680cc190310600bc1702d0440840f81e03a06c0d0190260480880f)]
theorem table2_0 : correct roots z2.1 d2_0 k2_0 = true := by decide +kernel
theorem single2_0 : fast roots z2.1 z2.2 d2_0 k2_0 1 = true := by decide +kernel
def q2_0 := quick z2.1 z2.2 d2_0 k2_0 2
theorem step2_0_0 : (pairRows.take 40).all q2_0 = true := by decide +kernel
theorem step2_0_1 : ((pairRows.drop 40).take 40).all q2_0 = true := by decide +kernel
theorem step2_0_2 : (((pairRows.drop 40).drop 40).take 40).all q2_0 = true := by decide +kernel
theorem step2_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q2_0 = true := by decide +kernel
theorem double2_0 : fast roots z2.1 z2.2 d2_0 k2_0 2 = true := by
  change pairRows.all q2_0 = true
  apply joinRows 40 step2_0_0
  apply joinRows 40 step2_0_1
  apply joinRows 40 step2_0_2
  exact step2_0_3
theorem checked2_0 : check roots z2.1 z2.2 d2_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table2_0 single2_0 double2_0
theorem pass2 : certify roots z2.1 z2.2 d2_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked2_0,Bool.and_self]
  · decide +kernel
theorem ready2 : ready (base roots) (OddTwo.Small.colour z2.1) z2.2 := word lab tri pass2
def z3 : ℕ × Shade := ((recBits% 11 0xd42a812860941181302203b12584b0560221440821032043046048590620a410488901142203004a092114220330540a41402604a0640a00e), 0)
def d3_0 : Data := ⟨![[(6, 2), (4, 4), (3, 5), (8, 1), (7, 6)], [(2, 7), (5, 8), (6, 3), (4, 2), (8, 4)], [(8, 7), (7, 8), (5, 1), (3, 4), (0, 2)], [(2, 5), (4, 8), (7, 2), (6, 1), (5, 4)]], ![[[24], [24, 96]], [[36]], [[257], [24, 257]], []]⟩
def k3_0 : Cache := ![(recBits% 11 0x3e0bc0f80a2d4568a50ea1942e85509a0f41a82aab552aa14628b514a21432853c6788f096c2d65a4a714d29852ca494828e5185c0b716c2d45a0ae15a2ac550a915029c530a50f81e0340670cc1902e85c0b41642c0570aa1001f83d0780d81a8330640c01702d0440841001f03a06c0d0190260480880f),(recBits% 11 0x3e0fc1781f0145e8b515a1b42e85508a0f415562ab552aa14728d518a2d45289510a1d432853c878cf016c2d65a4b414e29a528a494828c2e05b8ae15a2b0550a915029c5287c0f41e43c0680cc1942f05c0b61682c8560aa1001f83e06c0d41a0330620c01782e05a0881001f03a0700d81a0240440800f),(recBits% 11 0x1f09e0fc1518a2f45a8ad0ea1b43285d08a0eab1552a851ca354528850ea14f21e33c2780b616a2d25a0a714d298528a414728c2e05b8b51682b8568ab1542a0530a50f81e43c0680ce198328640bc1742e05b0b41602b8560aa1001f03c06c0d01982f05c0b41082003e0780e01a0320440800f),(recBits% 11 0x1f09e0fc0f80a3145e8b515a1d4368650ba1542684507a0aab155aa9550a3945a8a512a21431e23c2780b616a2d25a0a714c294524a394628a2dc5b0b515a2b0558a814e2985287c0f41e0340670cc1782e85c0b41642c0570aa1001f83e06c0d41a0330640c41802f05c0b41102103e0740d81a0240440800f)]
theorem table3_0 : correct roots z3.1 d3_0 k3_0 = true := by decide +kernel
theorem single3_0 : fast roots z3.1 z3.2 d3_0 k3_0 1 = true := by decide +kernel
def q3_0 := quick z3.1 z3.2 d3_0 k3_0 2
theorem step3_0_0 : (pairRows.take 40).all q3_0 = true := by decide +kernel
theorem step3_0_1 : ((pairRows.drop 40).take 40).all q3_0 = true := by decide +kernel
theorem step3_0_2 : (((pairRows.drop 40).drop 40).take 40).all q3_0 = true := by decide +kernel
theorem step3_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q3_0 = true := by decide +kernel
theorem double3_0 : fast roots z3.1 z3.2 d3_0 k3_0 2 = true := by
  change pairRows.all q3_0 = true
  apply joinRows 40 step3_0_0
  apply joinRows 40 step3_0_1
  apply joinRows 40 step3_0_2
  exact step3_0_3
theorem checked3_0 : check roots z3.1 z3.2 d3_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table3_0 single3_0 double3_0
theorem pass3 : certify roots z3.1 z3.2 d3_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked3_0,Bool.and_self]
  · decide +kernel
theorem ready3 : ready (base roots) (OddTwo.Small.colour z3.1) z3.2 := word lab tri pass3
def batch : Palette := [z0, z1, z2, z3]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B0

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B4
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z4 : ℕ × Shade := ((recBits% 11 0x3802a15419452865041282101988a2244082d03205306488841062082444808a11221031852094120228440600a41401a0320600b80d), 1)
def d4_0 : Data := ⟨![[(3, 6), (6, 7), (8, 2), (5, 5), (7, 3)], [(2, 6), (8, 3), (4, 2), (1, 4), (7, 7)], [(3, 2), (6, 0), (5, 4), (8, 8), (4, 7)], [(0, 7), (5, 2), (2, 0), (7, 4), (6, 3)]], ![[[136]], [[6], [20], [6, 17]], [[24], [72], [96]], [[36], [36, 129], [36, 257]]]⟩
def k4_0 : Cache := ![(recBits% 11 0x3e0fc0f80a314568a50ea1b42e85509a1141a82aaa552a354628b514a2143a863c8788f016c2d65a8a714d298528a494728a2d85a8b415c2b0558a914e2985287c0f61e83c8680ce198328640bc1702d85a0b015c2b0550800fc1f03d06a0d0198310600bc170220420800f01d03806c0d0190260480800f),(recBits% 11 0x1f07e0bc0518a2f45a8750ca1542683d05556aa954aa8518a2d4528850ea18f21e33c4784f016c2d45a4b414e29852ca514929051ca31451702dc5b0ae1582ac548a814e2985287c0f61e43c0680ca1782d85a0b21602a84007e0f81e8360680c81883005e0b81682003e0740e01b03404c0800f),(recBits% 11 0x3e13c1781f014628b515a2943a8650aa1341a82aac556aa954a8e518a2d45289510a1d432853c8780b616b29c534a614a292520a39451702dc5a8b415c2b4558aa1522a0530a50f41e4338650c81742e05b0b41602b8560aa1001f83e07a0d81a8340660c41802f0420800f81e03a06c0d01902604808810),(recBits% 11 0x1f09e0bc0f80a3145e8ad14a1d43685d0aa1341e832ac554aa55428e518a2d4528950ea18f19e23c05a8b496829a530a594a29051ca30b71682b8568ac1542a4540a70f81ec3d0790f01a0328640bc1742e05b0b41602b8560800fc1e83c06a0d0198320620c01702204207c0e81c03404c09011)]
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
theorem pass4 : certify roots z4.1 z4.2 d4_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked4_0,Bool.and_self]
  · decide +kernel
theorem ready4 : ready (base roots) (OddTwo.Small.colour z4.1) z4.2 := word lab tri pass4
def z5 : ℕ × Shade := ((recBits% 11 0xe02c03802a154194528208c0658688504a0840c814c092321041482092122240450890c41402484608a110188300540a4140240340580a00f), 2)
def d5_0 : Data := ⟨![[(1, 5), (4, 3), (5, 4), (8, 1), (6, 7)], [(8, 3), (6, 5), (3, 6), (4, 0), (7, 4)], [(5, 1), (8, 8), (3, 0), (2, 6), (7, 5)], [(7, 1), (2, 8), (5, 3), (4, 5), (6, 4)]], ![[[66], [24, 66]], [[24], [24, 65]], [], [[20], [20, 65]]]⟩
def k5_0 : Cache := ![(recBits% 11 0x7c1781f014628b515a2943a8650ba1341a82aac556aa954aa851ca3546289510a1d432853c6784f016b2d45a4b414c296520a394516e2d45a0ae15a2ac548a814c2943e07b0f01a0330640bc1742e0580ae1542003f07c0f01a8340660c41782e05a0881081f03a0700d81a02604808810),(recBits% 11 0x3e0fc1781a3145e8b515a1d43285d08a0f41955aa9550a354628b510a19429e43c6788f016c2d65a0a714d298528a494828e2e05b8b616a2d0570ad1562a8548a714c2943c8780d0198328640bc1702d85a0b215c2b0550800fc1e83606a0cc190310600b81682104007c0f01d03806c0c8130240440800f),(recBits% 11 0x7c1f82f014628b514a1d43685509a1141e82aab552aa146a8c516a2943a8650a790f19e23c25b0b596829c534a614b292520a394628a2e05b0b515c2b0558a91502983e07b0f21e0340660ca1782e85c0b61682c8580ae1582a84007a0f01b0350660c81883005c0881001f03c06c0d0190260480880f),(recBits% 11 0x7c2783f05e068c517a2d4528750da1942e85508a0f41a82aac556aa954a8e51aa2d44a8850ea18f19e13c05acb516829a530a594828c5145c0b71682b8568ab1542a4540a614a1e83c8780d01982f05c0b61682c8570ac1542003f0780d81a8340660c81883005e0b81082003c0740d8190260480880f)]
theorem table5_0 : correct roots z5.1 d5_0 k5_0 = true := by decide +kernel
theorem single5_0 : fast roots z5.1 z5.2 d5_0 k5_0 1 = true := by decide +kernel
def q5_0 := quick z5.1 z5.2 d5_0 k5_0 2
theorem step5_0_0 : (pairRows.take 40).all q5_0 = true := by decide +kernel
theorem step5_0_1 : ((pairRows.drop 40).take 40).all q5_0 = true := by decide +kernel
theorem step5_0_2 : (((pairRows.drop 40).drop 40).take 40).all q5_0 = true := by decide +kernel
theorem step5_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q5_0 = true := by decide +kernel
theorem double5_0 : fast roots z5.1 z5.2 d5_0 k5_0 2 = true := by
  change pairRows.all q5_0 = true
  apply joinRows 40 step5_0_0
  apply joinRows 40 step5_0_1
  apply joinRows 40 step5_0_2
  exact step5_0_3
theorem checked5_0 : check roots z5.1 z5.2 d5_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table5_0 single5_0 double5_0
theorem pass5 : certify roots z5.1 z5.2 d5_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked5_0,Bool.and_self]
  · decide +kernel
theorem ready5 : ready (base roots) (OddTwo.Small.colour z5.1) z5.2 := word lab tri pass5
def z6 : ℕ × Shade := ((recBits% 11 0xe01a872865041080d0156022244082904a0840e60491121240428820921222404508910c18830851094120230450880c8158190300580a00d), 2)
def d6_0 : Data := ⟨![[(1, 1), (7, 4), (5, 0), (8, 5), (4, 3)], [(5, 5), (7, 6), (3, 1), (8, 4), (6, 3)], [(2, 6), (6, 5), (7, 3), (5, 8), (4, 0)], [(8, 7), (4, 4), (2, 8), (6, 6), (0, 3)]], ![[[18], [258], [18, 33]], [[136], [66, 136]], [], [[17], [257], [12, 257]]]⟩
def k6_0 : Cache := ![(recBits% 11 0xf84f05e028c516a2b43a85d09a0f41a82aac554aa14728d518a254428750a790f19e13c05b0b596a2d25a0a714d298524a414728c2e05b8b51682b8568ab1522a05287b0f41e43c0670cc1943205c0b61602b8560aa1001f83e0780d81a8340660c41802e05a0841001f03a06c0d01902604808810),(recBits% 11 0x7c2782f014628ad14a1d43285d0aa1341e82aac556a3946a8c514a254428750a78cf11e12d65a4b414c296528a414628a2e05b8b616a2b8568ac15229c5307c0f61e0340670cc1943205e0ba1702d8590b015c2b0550800f41e03606a0cc190310600b81682104007c0f01d03806c0d0130240440800f),(recBits% 11 0x3e13c1f81f014628bd16a2b4368650ba1542684507a0cab155aa851ca3545a8a512a19429e43c4780b616b2d45a0a714d298528a494828e5145c0b616a2b8560ab15229c530a50f61e83c8670cc1942e85c0b41602b8560aa1001f83e07a0d81a0330640c01782e05a0881081f03a0700d8130240440800f),(recBits% 11 0xf84f07e0bc0d18a2f4568750da1942e83d06558aad552a9550a3946a8c516a21432853c8788f09e02d85a8b494e298528a394628a2e05b8b515c2b0558aa15029c5287c0f41e0340670c81782e85c0b41602b84007e0f01b0350660c81802f05c0b41081f03c0700d0190240440800f)]
theorem table6_0 : correct roots z6.1 d6_0 k6_0 = true := by decide +kernel
theorem single6_0 : fast roots z6.1 z6.2 d6_0 k6_0 1 = true := by decide +kernel
def q6_0 := quick z6.1 z6.2 d6_0 k6_0 2
theorem step6_0_0 : (pairRows.take 40).all q6_0 = true := by decide +kernel
theorem step6_0_1 : ((pairRows.drop 40).take 40).all q6_0 = true := by decide +kernel
theorem step6_0_2 : (((pairRows.drop 40).drop 40).take 40).all q6_0 = true := by decide +kernel
theorem step6_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q6_0 = true := by decide +kernel
theorem double6_0 : fast roots z6.1 z6.2 d6_0 k6_0 2 = true := by
  change pairRows.all q6_0 = true
  apply joinRows 40 step6_0_0
  apply joinRows 40 step6_0_1
  apply joinRows 40 step6_0_2
  exact step6_0_3
theorem checked6_0 : check roots z6.1 z6.2 d6_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table6_0 single6_0 double6_0
theorem pass6 : certify roots z6.1 z6.2 d6_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked6_0,Bool.and_self]
  · decide +kernel
theorem ready6 : ready (base roots) (OddTwo.Small.colour z6.1) z6.2 := word lab tri pass6
def z7 : ℕ × Shade := ((recBits% 11 0xe02c03502514a194102602c04624b096020b408604c01232144248310520824c4408610a1842885008e0c8188290500980d0190300540700c), 3)
def d7_0 : Data := ⟨![[(7, 2), (4, 7), (8, 4), (5, 0), (3, 5)], [(0, 0), (8, 5), (6, 2), (5, 4), (2, 1)], [(1, 4), (4, 6), (8, 8), (3, 1), (6, 5)], [(7, 7), (4, 4), (5, 2), (6, 0), (2, 5)]], ![[[24], [136], [24, 260]], [[5], [260]], [[66], [72], [18, 72]], []]⟩
def k7_0 : Cache := ![(recBits% 11 0x1f09e0fc0d18a2b4528750da1742684506a0aaa954a8e51aa3145a89510a1d431e43c4784f016b2d45a4b414e29a530a594a292520a39451702d85a8b415c2b0558aa15229c530a50f61e8340670cc1902f05c0b41642c0570aa0fc1f03d0780d41a0330640c01702d0440841001e03a0700d81a0240440800f),(recBits% 11 0x1f09e0fc1780a2f45a8750da1542684507558aad552a951ca354628b514a2143a863c8784f016c2d65a4b414e29a52ca51492905185b0b51682b0558aa15229c5307c0f61e43c0670cc1943205e0ba1702d8590b015c2b03f07c0f41e03606a0d0198320620bc1702104007c0f01c03404c09011),(recBits% 11 0x7c2783f014628bd15a2943a86d0ba1342283505558aa954aa851ca3545a8950ea19429e33c4784f01692d0534a614828e518a28b816e2d45a0ae1582ac548a814e2943e07a0f01a0338660c81782e85c0b21602a84007c0f01b0340660c41782e0440841001f03a0700d81a03204808810),(recBits% 11 0x1f09e0fc1781a2d4568a50ea1b42e85509a1141e83505558aa954a8e51aa3145a89510a1d431e43c2780b616a2d25a0a714c296528a494728c2dc5a8b415c2b4558aa1522a0530a50f81ec3c0670cc1902f05c0b41642c0570aa0fc1f03d0780d81a8340660c81883005e0b41082003e0700d0190240440800f)]
theorem table7_0 : correct roots z7.1 d7_0 k7_0 = true := by decide +kernel
theorem single7_0 : fast roots z7.1 z7.2 d7_0 k7_0 1 = true := by decide +kernel
def q7_0 := quick z7.1 z7.2 d7_0 k7_0 2
theorem step7_0_0 : (pairRows.take 40).all q7_0 = true := by decide +kernel
theorem step7_0_1 : ((pairRows.drop 40).take 40).all q7_0 = true := by decide +kernel
theorem step7_0_2 : (((pairRows.drop 40).drop 40).take 40).all q7_0 = true := by decide +kernel
theorem step7_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q7_0 = true := by decide +kernel
theorem double7_0 : fast roots z7.1 z7.2 d7_0 k7_0 2 = true := by
  change pairRows.all q7_0 = true
  apply joinRows 40 step7_0_0
  apply joinRows 40 step7_0_1
  apply joinRows 40 step7_0_2
  exact step7_0_3
theorem checked7_0 : check roots z7.1 z7.2 d7_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table7_0 single7_0 double7_0
theorem pass7 : certify roots z7.1 z7.2 d7_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked7_0,Bool.and_self]
  · decide +kernel
theorem ready7 : ready (base roots) (OddTwo.Small.colour z7.1) z7.2 := word lab tri pass7
def batch : Palette := [z4, z5, z6, z7]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready4
  · exact ready5
  · exact ready6
  · exact ready7
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B4

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B8
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z8 : ℕ × Shade := ((recBits% 11 0x380b00e00a835025141081701561a2141482103205304604911212404288389111422444086108188308520a2140248440640c01401a0320580680c), 2)
def d8_0 : Data := ⟨![[(3, 8), (4, 0), (7, 4), (5, 3), (8, 5)], [(3, 3), (6, 1), (1, 0), (8, 6), (4, 5)], [(0, 7), (5, 0), (6, 5), (2, 3), (7, 1)], [(7, 3), (5, 1), (8, 0), (4, 4), (2, 8)]], ![[], [[10], [24], [24, 66]], [[33], [33, 260]], [[260]]]⟩
def k8_0 : Cache := ![(recBits% 11 0xf83f03e028bd16a2b45286d0ca1742283d06a0aab155aa951aa2d45289510a19429e43c4784f016c2d65a8b494e29a52ca514929051ca30b816c2d45a0ae1582ac550a714c2943e07b0f41a0338660c81782e85c0b41642c0570aa0fc1f03d06c0d41a0330620c0178220420800f81e03a0700d0190260440800f),(recBits% 11 0x7c2782f03e028c516a2943a85d0aa1341e83505558aad552a951aa2d4528950ea19429e43c4780b616b2d4538a694a292520a39451702dc5b0b51682b8568ab1542a0538a614a1e83c8670cc1943205d0b61682c0570aa0fc1f03d06c0d41883005c0880f81e03a0700d81a03204c09010),(recBits% 11 0x7c1f82f0345a8ad14a1d4368650ba1542684507a0caad552a9550a3545a8a510a1d431e43c6780b616b2d2538a694b294524a41461702d85a0ae15a2b0548a80f81ec3d0790f01a0330650bc1742e05b0b41602b8560800f41e0350680cc190310600bc1102003e0780e81b03404c08810),(recBits% 11 0xf84f07e068bd14a1b42e85509a1141a82aac556aa954a8e51aa3145a89510a1d431e43c6788f016c2d65a8b496829c530a594a29051ca314516e2d85a0ae15a2b0550a915029c5287c0f41e43c0660ca1902f05c0b61682c8570aa0fc1f03d0780d81a8340640c41802e05a0841001f03c06c0d01902604808810)]
theorem table8_0 : correct roots z8.1 d8_0 k8_0 = true := by decide +kernel
theorem single8_0 : fast roots z8.1 z8.2 d8_0 k8_0 1 = true := by decide +kernel
def q8_0 := quick z8.1 z8.2 d8_0 k8_0 2
theorem step8_0_0 : (pairRows.take 40).all q8_0 = true := by decide +kernel
theorem step8_0_1 : ((pairRows.drop 40).take 40).all q8_0 = true := by decide +kernel
theorem step8_0_2 : (((pairRows.drop 40).drop 40).take 40).all q8_0 = true := by decide +kernel
theorem step8_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q8_0 = true := by decide +kernel
theorem double8_0 : fast roots z8.1 z8.2 d8_0 k8_0 2 = true := by
  change pairRows.all q8_0 = true
  apply joinRows 40 step8_0_0
  apply joinRows 40 step8_0_1
  apply joinRows 40 step8_0_2
  exact step8_0_3
theorem checked8_0 : check roots z8.1 z8.2 d8_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table8_0 single8_0 double8_0
theorem pass8 : certify roots z8.1 z8.2 d8_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked8_0,Bool.and_self]
  · decide +kernel
theorem ready8 : ready (base roots) (OddTwo.Small.colour z8.1) z8.2 := word lab tri pass8
def z9 : ℕ × Shade := ((recBits% 11 0x1c0580700542a8328208c0a80b01161221416819021813004889092021442083092122214318510a0124230450880c8180290500981281a0320600b80c), 2)
def d9_0 : Data := ⟨![[(1, 6), (3, 4), (5, 5), (4, 0), (7, 1)], [(8, 0), (4, 5), (2, 1), (7, 3), (5, 8)], [(7, 6), (8, 8), (3, 0), (2, 4), (6, 1)], [(8, 5), (5, 7), (6, 8), (0, 0), (4, 1)]], ![[[34]], [[20], [20, 34]], [], [[17], [17, 66]]]⟩
def k9_0 : Cache := ![(recBits% 11 0xf83f05e07c0518a2f45a8ad14a1d43686509a1141e83505556aa95428d518a2d4428650a790f19e13c05b0b596a2d0538a694b292520a39451702dc5a8ae1562a4540a614a1f03d0780d0198328640bc1702d8590ae1582a84007e0f01b0350680c41802f0440841001f03a0700d81a03204808810),(recBits% 11 0x7c2782f034628bd15a1d4368650ba1341e832ac554aa55428c516a2944a8750a788f09e02d85acb51692d0538a694c294524a414728c5145b8b51682b4560ab15029c530a50f61e83c0680c81782e85c0b41642c0570aa1001f83c06c0d0198320620c01782e05a0881081f03c0700d0190260480800f),(recBits% 11 0x3e13c1f82a3145a8a50ea1942a84d08a0f415562ab552a3946a8c512a2143a863c6788f09e02d65a4b414d29852ca514728c5145c0b616a2b8568ab1542a4540a714c2943e07b0f01a0330650c81782e85c0b61682c8580ae1582a84007a0f01b0350660c81883005c0881001f03c0740d8190240440800f),(recBits% 11 0x1f09e0fc1518a2f45a8ad0ea1b43285d09a0f419562ab554aa55428e51aa2d4528950ea18f21e33c05b0b596829c534a594928c5145c0b716c2d0570ac1542a4538a50f61e43c0670cc1943205d0b816c2d0570aa1001f83e07a0d81a8340660c81882f05c0b4110210400780e81a0320440800f)]
theorem table9_0 : correct roots z9.1 d9_0 k9_0 = true := by decide +kernel
theorem single9_0 : fast roots z9.1 z9.2 d9_0 k9_0 1 = true := by decide +kernel
def q9_0 := quick z9.1 z9.2 d9_0 k9_0 2
theorem step9_0_0 : (pairRows.take 40).all q9_0 = true := by decide +kernel
theorem step9_0_1 : ((pairRows.drop 40).take 40).all q9_0 = true := by decide +kernel
theorem step9_0_2 : (((pairRows.drop 40).drop 40).take 40).all q9_0 = true := by decide +kernel
theorem step9_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q9_0 = true := by decide +kernel
theorem double9_0 : fast roots z9.1 z9.2 d9_0 k9_0 2 = true := by
  change pairRows.all q9_0 = true
  apply joinRows 40 step9_0_0
  apply joinRows 40 step9_0_1
  apply joinRows 40 step9_0_2
  exact step9_0_3
theorem checked9_0 : check roots z9.1 z9.2 d9_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table9_0 single9_0 double9_0
theorem pass9 : certify roots z9.1 z9.2 d9_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked9_0,Bool.and_self]
  · decide +kernel
theorem ready9 : ready (base roots) (OddTwo.Small.colour z9.1) z9.2 := word lab tri pass9
def z10 : ℕ × Shade := ((recBits% 11 0x380b00e00a8728a50411808c45882c144082cc0122242424831052082284488810c1482404608a0c8188300540941201a03205c0700c), 0)
def d10_0 : Data := ⟨![[(2, 1), (4, 3), (0, 2), (5, 6), (7, 5)], [(6, 4), (5, 8), (2, 5), (4, 7), (8, 3)], [(3, 8), (5, 3), (8, 4), (6, 5), (7, 6)], [(1, 3), (4, 5), (3, 2), (7, 4), (8, 6)]], ![[[17], [17, 136]], [[20]], [[72], [33, 72]], [[10], [10, 17]]]⟩
def k10_0 : Cache := ![(recBits% 11 0x3e0fc1781f014628bd15a1d4368650ba1542684506556aa954a8d518a2d4528850ca14f21e23c25b0b51692d0538a694b294524a414628a2e05b0b515c2b0558aa1522985287c0f61e83c0680ce1982f05d0b81642a84007e0f81e83606a0d0198320620c01682204007c0e81c0340480800f),(recBits% 11 0x3e0bc0f80a2f4568a50da1942e85508a0f41a82aac556aa954aa851ca354628a512a2143a8650a790f19e22d85acb516929c534a614b29251ca30b816e2d0570ac1542a4540a70f81e83c8780d01942f05c0b61682c8570ac1542003d0780d81a8340660c01782e05a0881081f03c0740e0190260480800f),(recBits% 11 0x1f07e07c0518a2f4568a50ea1b42e85509a1141a82aab554aa546a8c516a2143a8650a790f11e02d45a4a714c296528a494728c5145c0b716c2d0570ad1582a8548a814a1f03d87a0f21a0338650c81782e85c0b61682c0570ac1542003f07c0f41b0350660c41802f0420800f81e03a0700d81a0260440800f),(recBits% 11 0x1f05e07c0517a2b45286d0ca1742283d06a0aab154aa851ca3145a8950ea19429e43c6788f09e02d65a4b414e29a52ca494828e518a28b816e2d85a8b415c2b4560ab15229c530a50f81ec3c0680cc1902f05d0b81602b8550800fc1e83c06c0cc1883005c0841001f03a0700d81a03204c09011)]
theorem table10_0 : correct roots z10.1 d10_0 k10_0 = true := by decide +kernel
theorem single10_0 : fast roots z10.1 z10.2 d10_0 k10_0 1 = true := by decide +kernel
def q10_0 := quick z10.1 z10.2 d10_0 k10_0 2
theorem step10_0_0 : (pairRows.take 40).all q10_0 = true := by decide +kernel
theorem step10_0_1 : ((pairRows.drop 40).take 40).all q10_0 = true := by decide +kernel
theorem step10_0_2 : (((pairRows.drop 40).drop 40).take 40).all q10_0 = true := by decide +kernel
theorem step10_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q10_0 = true := by decide +kernel
theorem double10_0 : fast roots z10.1 z10.2 d10_0 k10_0 2 = true := by
  change pairRows.all q10_0 = true
  apply joinRows 40 step10_0_0
  apply joinRows 40 step10_0_1
  apply joinRows 40 step10_0_2
  exact step10_0_3
theorem checked10_0 : check roots z10.1 z10.2 d10_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table10_0 single10_0 double10_0
theorem pass10 : certify roots z10.1 z10.2 d10_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked10_0,Bool.and_self]
  · decide +kernel
theorem ready10 : ready (base roots) (OddTwo.Small.colour z10.1) z10.2 := word lab tri pass10
def z11 : ℕ × Shade := ((recBits% 11 0x380b00e00a83502514138130116022144082d03204306480851051242444808a110218428610a41442504909011c190300540a4130250480640c016), 7)
def d11_0 : Data := ⟨![[(4, 5), (7, 6), (1, 1), (3, 8), (8, 0)], [(7, 2), (5, 0), (6, 5), (2, 1), (8, 6)], [(5, 3), (8, 5), (3, 0), (4, 4), (2, 2)], [(6, 6), (0, 3), (5, 2), (7, 4), (4, 0)]], ![[[10], [130]], [], [[12], [24], [24, 34]], [[33], [65]]]⟩
def k11_0 : Cache := ![(recBits% 11 0xf83f05e028b515a2943685d0aa1141a82aac554aa14728a512a21439e43c4784f016c2d25a0a714d296528a494828e518a28b816e2d85a8b415c2b4558a915029c5287c0f41e4340670cc1782e85b0b215c2b04007c0f41b0320620bc1702d0440840f81e03a0700d81a0320480800f),(recBits% 11 0x7c1f82f0345a8ad14a1b43285d07a0d415562ab554aa54728d518a2d44a8850c790f19e02d85a4b414e29a52ca51492905185c0b61682b8568aa15029c5287c0f61e83c8660ca1902f05d0b816c2d0590b015c2b0550800f41e0350680cc190310600bc1702d0440800f81e03a06c0d0190260480880f),(recBits% 11 0xf84f07e0bc0517a2d45286d0ca1542684507a0aab155aa951ca354628b514a254428750a790f19e23c25b0b59692d0538a614b294520a394628a2dc5b0b515c2b4560a915029c530790f0198328640bc1702d85a0b215c2b05507e0f01b0350660c81883005c0b41082003e06c0d0190260480800f),(recBits% 11 0xf84f05e07c0518a2f45a8ad14a1d43685d0aa1342283d05558aa95428e518a2d4528950ea14f21e33c25b0b596a2d2538a614b2925205c0b716a2d0570ad1562a8548a80f61e43c0670cc1942e85c0b61682c0570aa1001f83e07a0f01b0350680cc1883005e0b4110210400780e81b0320480880f)]
theorem table11_0 : correct roots z11.1 d11_0 k11_0 = true := by decide +kernel
theorem single11_0 : fast roots z11.1 z11.2 d11_0 k11_0 1 = true := by decide +kernel
def q11_0 := quick z11.1 z11.2 d11_0 k11_0 2
theorem step11_0_0 : (pairRows.take 40).all q11_0 = true := by decide +kernel
theorem step11_0_1 : ((pairRows.drop 40).take 40).all q11_0 = true := by decide +kernel
theorem step11_0_2 : (((pairRows.drop 40).drop 40).take 40).all q11_0 = true := by decide +kernel
theorem step11_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q11_0 = true := by decide +kernel
theorem double11_0 : fast roots z11.1 z11.2 d11_0 k11_0 2 = true := by
  change pairRows.all q11_0 = true
  apply joinRows 40 step11_0_0
  apply joinRows 40 step11_0_1
  apply joinRows 40 step11_0_2
  exact step11_0_3
theorem checked11_0 : check roots z11.1 z11.2 d11_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table11_0 single11_0 double11_0
theorem pass11 : certify roots z11.1 z11.2 d11_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked11_0,Bool.and_self]
  · decide +kernel
theorem ready11 : ready (base roots) (OddTwo.Small.colour z11.1) z11.2 := word lab tri pass11
def batch : Palette := [z8, z9, z10, z11]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready8
  · exact ready9
  · exact ready10
  · exact ready11
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B8

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B12
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z12 : ℕ × Shade := ((recBits% 11 0xd409470460840a81101a02c04622b0960a2144082903982244484901092104188209212224044862094124240450880c8180250300580700d), 0)
def d12_0 : Data := ⟨![[(6, 6), (7, 1), (4, 5), (1, 8), (8, 4)], [(8, 2), (5, 1), (2, 8), (7, 5), (3, 6)], [(6, 8), (2, 6), (0, 1), (4, 2), (5, 5)], [(5, 3), (8, 6), (7, 7), (4, 8), (3, 1)]], ![[[130], [258], [65, 130]], [[12], [12, 34]], [[65]], [[136]]]⟩
def k12_0 : Cache := ![(recBits% 11 0x7c1f82f0145e8b515a2942e85508a0f41a82aac556aa95428c514a2543a853c6788f096c2d65a8b494e29852ca494828c2e05b8b616a2d0570ac1562a8548a814e2985287b0f21e0340670ca1902f05b0b41642c0560aa1001f83d0780d81a0330640c41802f05c0b41102003c0700d81a03204c08810),(recBits% 11 0x1f09e0bc0d18a2f4568750ca1742684507a0caa954aa851ca3145a8a512a19429e43c6788f016b2d45a4b414e29a530a594a29251ca31451702dc5a0ae15a2b0548a814e2943d87a0f21e0340670ca1902f05d0b816c2d0590b015c2b05507a0f01a8340660c81802f05c0881081e03a0700d0190240440800f),(recBits% 11 0x7c2783f05e07c0518a2f45a8a50da1942e85509a1141a82aac556aa954aa851ca354628b514a25442863c6788f096c2d65a8b494e29a530a594828c2dc5b0b41582ac550a814c2943e07a0f21e0340660c81782e05b0b41642b05507e0f81e03606a0d0198320620b8168220420780e81c03204c0900f),(recBits% 11 0x3e13c1f80a3145e8b50ea1b43285509a1141555aa951ca3545a8a512a19429e43c6788f096b2d25a0a714d29852ca494828e518a28b816e2d4570ad1582ac548a814e2983d0790f01a0330650c81782d85a0b215c2b03f07c0f41e0350680cc1903005e0b81682104007c0f01d03806c0d0190260480880f)]
theorem table12_0 : correct roots z12.1 d12_0 k12_0 = true := by decide +kernel
theorem single12_0 : fast roots z12.1 z12.2 d12_0 k12_0 1 = true := by decide +kernel
def q12_0 := quick z12.1 z12.2 d12_0 k12_0 2
theorem step12_0_0 : (pairRows.take 40).all q12_0 = true := by decide +kernel
theorem step12_0_1 : ((pairRows.drop 40).take 40).all q12_0 = true := by decide +kernel
theorem step12_0_2 : (((pairRows.drop 40).drop 40).take 40).all q12_0 = true := by decide +kernel
theorem step12_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q12_0 = true := by decide +kernel
theorem double12_0 : fast roots z12.1 z12.2 d12_0 k12_0 2 = true := by
  change pairRows.all q12_0 = true
  apply joinRows 40 step12_0_0
  apply joinRows 40 step12_0_1
  apply joinRows 40 step12_0_2
  exact step12_0_3
theorem checked12_0 : check roots z12.1 z12.2 d12_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table12_0 single12_0 double12_0
theorem pass12 : certify roots z12.1 z12.2 d12_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked12_0,Bool.and_self]
  · decide +kernel
theorem ready12 : ready (base roots) (OddTwo.Small.colour z12.1) z12.2 := word lab tri pass12
def z13 : ℕ × Shade := ((recBits% 11 0x380700542a8128a50c1282304205c04622b091122144082904207304604c0120214424830911202202804a092120228440660a4140260480580a80d), 1)
def d13_0 : Data := ⟨![[(1, 4), (3, 2), (7, 0), (2, 5), (6, 3)], [(4, 2), (2, 4), (6, 8), (5, 5), (8, 0)], [(7, 6), (8, 4), (5, 2), (4, 8), (0, 7)], [(3, 4), (6, 0), (5, 8), (4, 6), (8, 2)]], ![[[6], [10], [130]], [], [[129]], [[24], [24, 258]]]⟩
def k13_0 : Cache := ![(recBits% 11 0xf83f03e028c516a2b4528750da1942e84d08a0f41a82aac556aa14728b512a21432853c6788f09e02d65a8b414d29852ca414728c2d85a8b415c2b4560ab1522a0530a50f81ec3c0680cc1943205e0ba1702d8580ae1582a84007c0f01a8340620bc1682203e0740d81a03204c09011),(recBits% 11 0x1f07e0bc0f80a2f45a8a50da1742a84507a0d415562ab554aa55428e518a2d45289510a19429e43c2780b616b2d25a0a714d296528a494828a2e05b0b415c2b0558aa14e2985287b0f41e4340670cc1782e85c0b61642c0570ac1001f83c06c0d41a0330640c41782e05a0841001e03a0700d81902604808810),(recBits% 11 0xf84f07e0a8bd16a2943a8650aa1141e82aab554aa54728d518a2d43a863c6784f016c2d65a8b496829c534a614b29051ca28b816e2d45a0ae15a2ac550a814c2943e07a0f21e0340660ca1902e05b0b415c2b0550800f81e83c06c0d41a0330640c01782e05a0881082003e0780e01b0340480800f),(recBits% 11 0x1f07e0bc0f80a2f45a8ad14a1b42e85508a0f41a82aac556aa954a8e51aa3145a8a512a21432853c878cf016c2d65a8a714c294524a41471702dc5a8b415c2b4558aa1522a05287c0f41a0330650c81782e05b0b41642b8560aa1001f83d06c0d41a0330620c01782e0440841001e03a06c0d0190240440800f)]
theorem table13_0 : correct roots z13.1 d13_0 k13_0 = true := by decide +kernel
theorem single13_0 : fast roots z13.1 z13.2 d13_0 k13_0 1 = true := by decide +kernel
def q13_0 := quick z13.1 z13.2 d13_0 k13_0 2
theorem step13_0_0 : (pairRows.take 40).all q13_0 = true := by decide +kernel
theorem step13_0_1 : ((pairRows.drop 40).take 40).all q13_0 = true := by decide +kernel
theorem step13_0_2 : (((pairRows.drop 40).drop 40).take 40).all q13_0 = true := by decide +kernel
theorem step13_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q13_0 = true := by decide +kernel
theorem double13_0 : fast roots z13.1 z13.2 d13_0 k13_0 2 = true := by
  change pairRows.all q13_0 = true
  apply joinRows 40 step13_0_0
  apply joinRows 40 step13_0_1
  apply joinRows 40 step13_0_2
  exact step13_0_3
theorem checked13_0 : check roots z13.1 z13.2 d13_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table13_0 single13_0 double13_0
theorem pass13 : certify roots z13.1 z13.2 d13_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked13_0,Bool.and_self]
  · decide +kernel
theorem ready13 : ready (base roots) (OddTwo.Small.colour z13.1) z13.2 := word lab tri pass13
def z14 : ℕ × Shade := ((recBits% 11 0x1c0150aa0d409452820940a813016023134448290420640a810c112020c41049091112220428620c2144240460620c01481a0320600a00f), 1)
def d14_0 : Data := ⟨![[(4, 5), (8, 8), (0, 6), (5, 7), (6, 2)], [(7, 6), (5, 8), (2, 5), (4, 3), (3, 7)], [(4, 8), (7, 2), (6, 3), (8, 0), (1, 4)], [(2, 0), (6, 6), (8, 2), (3, 8), (7, 3)]], ![[[33], [65]], [[12], [24], [36]], [[66], [20, 66]], [[12], [12, 258]]]⟩
def k14_0 : Cache := ![(recBits% 11 0xf84f07e0bc0518a2f45a8a50ea1b42a84d08a0aab155aaa552aa14728d518a2d44a8650a788f09e02d65a8b496829a530a594a2905185c0b51682b8560ab1542985287c0f61e4338660ca1782e85c0b61642c0560800fc1f03d0780d41a0330640c41802e05a0881001f03c0740e01a03204c0900f),(recBits% 11 0xf84f07e0bc0d18a2f4568a50ea1b43285d09a0f41a82aab554aa54728d516a2143a863c878cf11e02d65a8b496829c534a614b294524a414628a2e05b8ae1582a8548a814e2943d0790d01943205e0b816c2d0590ae1582a83d0780d41a0330640c01782e05a0840f81e03a0700d0190260480880f),(recBits% 11 0x3e13c1780a2d4568a50ca1742a84d06a0aaad552a851aa3145289510a1d429e33c2780b616b2d25a0a594a292520a31451702dc5b0b51682b4558aa1522a0538a50f81ec3d0790d019c3305d0b816c2c0570ac1001f83d0780d41a0320620bc1702d0420800f81e03a0700d81a03204808810),(recBits% 11 0x1f07e07c0518a2f4568750da1542283505554aa55428d518a2d4528850ea19429e43c6788f016c2d45a0a714d298524a414728a2e05b8b615a2b0558aa1522a0530a50f81e83c0680ce1942f05d0b816c2d0590b015c2b05507c0f41b0330640c41782e0440841001f03a0700d81a0260440800f)]
theorem table14_0 : correct roots z14.1 d14_0 k14_0 = true := by decide +kernel
theorem single14_0 : fast roots z14.1 z14.2 d14_0 k14_0 1 = true := by decide +kernel
def q14_0 := quick z14.1 z14.2 d14_0 k14_0 2
theorem step14_0_0 : (pairRows.take 40).all q14_0 = true := by decide +kernel
theorem step14_0_1 : ((pairRows.drop 40).take 40).all q14_0 = true := by decide +kernel
theorem step14_0_2 : (((pairRows.drop 40).drop 40).take 40).all q14_0 = true := by decide +kernel
theorem step14_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q14_0 = true := by decide +kernel
theorem double14_0 : fast roots z14.1 z14.2 d14_0 k14_0 2 = true := by
  change pairRows.all q14_0 = true
  apply joinRows 40 step14_0_0
  apply joinRows 40 step14_0_1
  apply joinRows 40 step14_0_2
  exact step14_0_3
theorem checked14_0 : check roots z14.1 z14.2 d14_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table14_0 single14_0 double14_0
theorem pass14 : certify roots z14.1 z14.2 d14_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked14_0,Bool.and_self]
  · decide +kernel
theorem ready14 : ready (base roots) (OddTwo.Small.colour z14.1) z14.2 := word lab tri pass14
def z15 : ℕ × Shade := ((recBits% 11 0xe02c0350250c0a81101988b105868810520640a810c112224242483104124240430850c4180290510a0128248320540a4140250480600a80f), 4)
def d15_0 : Data := ⟨![[(6, 8), (8, 3), (3, 0), (0, 1), (5, 7)], [(1, 3), (7, 2), (6, 0), (2, 6), (3, 8)], [(7, 0), (4, 3), (8, 8), (6, 7), (5, 1)], [(2, 8), (5, 3), (7, 5), (8, 7), (4, 2)]], ![[[9]], [[66], [72]], [], [[20], [36]]]⟩
def k15_0 : Cache := ![(recBits% 11 0x1f09e0fc1780a3145e8a50ea1b43285509a0f415562a9550a3946a8c516a2943a8650a78cf11e12d85acb494e29a530a594928e5185b8b616a2d0568ab15429c530a50f81ec3c8780ce198328640bc1742e05b0b41642b0550800fc1e83c06a0cc1903105a0881001f03c0740d81a03204c08810),(recBits% 11 0xf84f05e028c515a2943a86d0ca1742684507a0d41555aaa550a3946a8c512a2143a853c878cf09e02d25a0a714d292520a31451702d85a8b415c2b4558a914e2985287b0f41e43c0680cc1943205e0b816c2c8580ac1541f03d0780d41a0330600bc1702204007c0e81b03204808810),(recBits% 11 0x7c2783f034628bd15a1d43685d0aa1342283505556aa954a8e51aa3145a8950ea18f11e13c05b0b51692d0538a614b294524a394628a2dc5b0b51682b4560ab15029c530a50f81ec3d0780d01983205e0ba1702d0590b015c2003f07c0f41e0360680cc190310600bc1682104007c0f01d03806c0d0190260480800f),(recBits% 11 0x3e13c0f80a3145a8ad0ea1742a84d07a0d415562ab552aa14728d516a2944a8650a790f19e23c05b0b596a2d25a0a694c296528a494828c5145c0b715c2b4560aa1522a0538a50f61e43c0660ca1742e05b0b41602b8560aa1001f83e07a0d81a0330640c41802f05a0881082003e0700d81a02604808810)]
theorem table15_0 : correct roots z15.1 d15_0 k15_0 = true := by decide +kernel
theorem single15_0 : fast roots z15.1 z15.2 d15_0 k15_0 1 = true := by decide +kernel
def q15_0 := quick z15.1 z15.2 d15_0 k15_0 2
theorem step15_0_0 : (pairRows.take 40).all q15_0 = true := by decide +kernel
theorem step15_0_1 : ((pairRows.drop 40).take 40).all q15_0 = true := by decide +kernel
theorem step15_0_2 : (((pairRows.drop 40).drop 40).take 40).all q15_0 = true := by decide +kernel
theorem step15_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q15_0 = true := by decide +kernel
theorem double15_0 : fast roots z15.1 z15.2 d15_0 k15_0 2 = true := by
  change pairRows.all q15_0 = true
  apply joinRows 40 step15_0_0
  apply joinRows 40 step15_0_1
  apply joinRows 40 step15_0_2
  exact step15_0_3
theorem checked15_0 : check roots z15.1 z15.2 d15_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table15_0 single15_0 double15_0
theorem pass15 : certify roots z15.1 z15.2 d15_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked15_0,Bool.and_self]
  · decide +kernel
theorem ready15 : ready (base roots) (OddTwo.Small.colour z15.1) z15.2 := word lab tri pass15
def batch : Palette := [z12, z13, z14, z15]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready12
  · exact ready13
  · exact ready14
  · exact ready15
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B12
