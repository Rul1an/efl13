module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B4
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

def z4 : ℕ × Shade := ((recBits% 11 0xd82b0108208c108170158028244488508a0d418508a094026642483105184304508a01202284488810e1842904808c1101501a0320580a814), 1)
def d4_0 : Data := ⟨![[(8, 4), (7, 5), (4, 3), (5, 2), (1, 0)], [(3, 7), (5, 0), (8, 6), (6, 4), (2, 5)], [(0, 4), (1, 5), (7, 7), (4, 8), (6, 0)], [(6, 3), (7, 8), (2, 0), (3, 5), (8, 7)]], ![[[160]], [], [[17], [80], [10, 80]], [[260], [136, 260]]]⟩
def k4_0 : Cache := ![(recBits% 11 0x34b295d2aa534628bd15a1b43285d09a0f419e23c3784f0192322558aad552a8530a594a194326644c814c296528a494828e518a28f41e23c0660c91902e05b0b51682b0558aa15229c530a50f81e43c0680ce1942e85b0b41642c05506a0d01983005e0b81682104007c0f01d03806c0d019),(recBits% 11 0x69652ba5345e8ad14a1d43685d0aa1342283505788f09e0bc0648c89902ac556aa54ba9652aa50ca192322538a614b294524a31451e83cc780cc1963285b8b61682b8568ac1522a0538a50f81ec3d0790cc1943205e0ba1702d85a0b015c2b05506c0d0198310600bc1081f03c0700d81a),(recBits% 11 0x1a594ae95529a514628bd16a2b4528750ca1542684507a0cf0de0bc0648c8d90aac556aa55429852ea554a191320534a614a29051ca30f41e43c4780cc196328648c81702dc5b0b51682b8568aa15229c5307c0f41e43c0680cc1942f05c0b41642b83606a0d01802f05c0881082003c0740e01a),(recBits% 11 0x34aa94d28a2f45686d0ca1542283d06a0af11e1bc2648c8d91320558aa95429852ea50c9992322538a694c296524a414728c3d0798f21e23c0660ca1922e05b8b51682b4560ab1542a4540a714a1f03d0790f01a0338650c81782e85c0b61682c8570ac1541b0340660c81882e05a0881081f03c0700d019)]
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
def z5 : ℕ × Shade := ((recBits% 11 0xd8284308208c0a81301d81301600a0540221424839061412804c89890820a304510a0120228448880c6148288500941101302504806c0a814), 2)
def d5_0 : Data := ⟨![[(8, 1), (5, 8), (2, 5), (4, 6), (6, 0)], [(2, 0), (7, 1), (0, 6), (8, 7), (4, 5)], [(1, 3), (3, 4), (7, 8), (6, 5), (5, 6)], [(0, 4), (6, 8), (3, 1), (8, 5), (7, 6)]], ![[[36], [36, 80]], [[17], [20]], [[40], [160], [6, 40]], [[257]]]⟩
def k5_0 : Cache := ![(recBits% 11 0x1a594ae95529a3145e8ad0ea1942e84d08a0ef0de13c1780c9191b22640ab155aaa552aa14c29752aa50c9191320534a614b29051ca31451e83c8780cc1963205c0b715c2b4560aa15029c5287c0f41e0340650c81782e05b0b41642b85606a0d0198320620c01782e05a0881081e03a0700d019),(recBits% 11 0x34b295529a514628b515a1d42e85509a0d415e23c2780c9191b22640ab155aaa550a614ba96326648c899029c534a614a292520a31451e63c8788f0196328648c81702dc5b0ae1582ac550a91502983d87a0f21e0330650ba1702d85a0b01541b0350680cc1882e05a0881082003e0740e01a),(recBits% 11 0x34b295d2aa3145e8b515a294368650ba1342283505788f05e0323642ab155aa8530a5d4a194324644a714c296524a394628a3cc790f11e0328640b716c2d45a0ad1582ac540a714c2943e07b0f01a0338660ca1902f05d0b81642c0570ac1541b0350680c41802f05a0881081f03a0700d81a),(recBits% 11 0x696529a514628b515a2943285d0aa1341de1bc2780c8d91321640aad54aa852ea594a994326648c814e29a528a494828e3d0798f21e23c0660c91902e05b8b51682b8568ac1562a8548a814e2983e07b0f01a0338660ca1902f05d0b816c2c8580ac0d81a8330640c41802e0440841001e03a0700d81a)]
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
def z6 : ℕ × Shade := ((recBits% 11 0x1c8160ac0c2184102a04c0880ea0d11221422838a0933210414820c21802484488810a188308600a2140250490520981201a0300580a814), 0)
def d6_0 : Data := ⟨![[(7, 7), (0, 6), (8, 4), (2, 1), (6, 5)], [(3, 4), (5, 1), (6, 7), (7, 5), (8, 2)], [(4, 8), (6, 4), (2, 6), (8, 5), (3, 1)], [(0, 1), (4, 4), (7, 3), (1, 8), (5, 7)]], ![[[5]], [], [], [[34], [160]]]⟩
def k6_0 : Cache := ![(recBits% 11 0x69652ba534a28c515a2943a86d0ba1342282bc3784f0592323644c85562ab554a614b295326648c899029852ca514828e514798f21e23c0660cb194324640b816a2d0570ad1582ac550a915029c5287c0f61e83c8680cc1943205e0ba1702d0590b015c2a83606a0d0198320600bc1682003e0780e81b),(recBits% 11 0x1a574aa94d17a2d4568a50da1742a84507a0d415e23c1780c9191320558aa954a9652aa50c9991320538a694a292520a31451e83c8780cc1963285c0b716c2b8568ac1542a0538a50f81ec3c8680ce198328640bc1742e05b0b41642c0570ac1541a8340660c41782e0440800f81e03a0700d019),(recBits% 11 0xd2aa534a28c515a2943a8650ba1542683d06788f0de13c0648c8d91321556aa55429852ea554a194326648a694c294524a414728a3d0790f1196328648c81702dc5a0ae15a2b0558aa1522a0538a614a1ec3d0790d019c3285e0ba16c2c8580ae1581a8340660c81782e05a0880f81e03a0700d019),(recBits% 11 0xd2ca574a694518a2f45a8ad14a1942e85509a0f419e23c3782f0190b20558aad54aa8530a5d4aa9432864cc919029c530a5949290518798f21e032c650c91902dc5b0b41562a8540a714c1ec3d0780d019c3205e0b81682c8580ae0d81a0330640c41802f05c0881001f03c0700d81a)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x721c228430460840880ac0540a804248450820e2845009810a212414820c11462484808a112220430850c4148288490901101502804c09412019), 2)
def d7_0 : Data := ⟨![[(7, 5), (1, 0), (3, 3), (8, 4), (0, 8)], [(1, 8), (6, 4), (4, 7), (7, 6), (5, 1)], [(2, 8), (8, 5), (5, 4), (4, 0), (6, 7)], [(7, 1), (0, 5), (8, 7), (6, 8), (2, 4)]], ![[[10], [136]], [[34], [66], [17, 66]], [[36], [80], [40, 80]], [[132], [65, 132], [80, 132]]]⟩
def k7_0 : Cache := ![(recBits% 11 0x34b294d28a314568a50ea1942a83d06a0af11e1bc2782c9191b21558aad4c29752ca54ca193324644a714d298528a414628a3d0798f21e23c0658c91902e05b8b616a2b8568ac1542a0538a614a1f03c8780d019c330650c81782e85a0b015c2b05506c0d41802e05a0881082003c0700d819),(recBits% 11 0x34b295529a514628bd16a2b45286d0ca1742684507a0d415e23c2780c8990b20558aa954aa8530a554a194326640a714c292520a39451e63c4780cb1943245b8b616a2d0568ab14e2985287c0f61e0340650c81782e85b0b01582a83606a0d0198310600b8168220420800f81d03806c0d019),(recBits% 11 0x1a594ae95528a3145e8b50ea1b43285509a1141e82bc3784f05e0324646c85902ac554aa55429752ca54c919029a530a594a29051ca31451e83c4780cc1963245c0b715a2ac550a91502985287c0f21e0340660ca1782e05b0b41642b8560aa0d81a8340640c01782e05a0881082003e0740d81a),(recBits% 11 0x69652ba534a28bd15a2943a86d0ba1342282bc4784f0592323644c85562ab554aa54ba95328648c814e29852ca514928e5147a0f31e43c4780cc194324640b716c2d0570ad1562a8548a814e2943d87a0f21e0338660ca1902f05d0b816c2d0590b015c1b0350680c81883005a0841001f03c0700d819)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B4
