module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6.B4
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [131, 304, 328, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z4 : ℕ × Shade := ((recBits% 11 0xe13a45482614c198102a04c04600a0940242482885071813005048911122042c510a11202143104a090114220310600a0130250480640b015), 1)
def d4_0 : Data := ⟨![[(7, 0), (4, 8), (8, 3), (0, 5), (6, 4)], [(8, 2), (5, 4), (1, 3), (3, 0), (0, 8)], [(6, 6), (3, 8), (7, 7), (2, 4), (8, 0)], [(1, 7), (2, 5), (5, 8), (7, 3), (8, 4)]], ![[[17], [65]], [[33], [34], [12, 33]], [[68]], [[160], [160, 258]]]⟩
def k4_0 : Cache := ![(recBits% 11 0x68750da1742a84d06a0af0de13c1648c8990ad45a6b49562ab554aa4f19e13c064cc91902ae558aa95429a530a514728c330658ca1923205c0b716c2d45a0ae15a2b0558a914e2985287b0f41e0340670cc1782e05a0b21542003f07a0f01b0350680cc1903105e0b8168220420800f81e03a06c0d019),(recBits% 11 0x68750da1742283d06788f0de13c1780c9191b22640b5169ad25a2b41562aa552790f19e032864cc91912b055cab1552a8534a594a28e518a28cc1943205c0b716c2d0570aa15029c3e07a0f01a0330650c81782e85b0b41602b0550800f41e0360660c81782e05a0881081f03806c0d019),(recBits% 11 0xd0da1942e84507a0d415e23c3782c9191b21640b5169ad1558aad541e43c6788f0994326648c89582aa538a694c29051ca30cc1963285c0b616a2d0568ac1562a8548a814e2985287c0f41e0330650c81782e85c0b61682c8580ae1582a84007c0f01b0350680c81883005a0881001f03c0740d81a),(recBits% 11 0x34368650ba1141e83505788f09e0bc0648c816a2d25a2b41562aa552aa0f21e13c0650c9992322640ac1572ac538a694b292520a394628a330658c91902e05b8b415c2b4558a91502985287b0f41e43c0680ce1983205e0ba1702c8570ac1542003e0780d81a8340660c41802f05c0881082003a0700d819)]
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
def z5 : ℕ × Shade := ((recBits% 11 0xe12c2384260cc0815022023004868891020e304508a0111220428849051422484808b10c214420620c2180290510900c01482804c0940c817), 1)
def d5_0 : Data := ⟨![[(8, 4), (3, 8), (7, 6), (4, 2), (1, 7)], [(7, 3), (5, 6), (8, 8), (3, 4), (2, 0)], [(8, 2), (1, 0), (4, 4), (0, 3), (6, 7)], [(8, 6), (7, 2), (6, 8), (2, 4), (0, 5)]], ![[[24], [144], [144, 258]], [[160]], [[17], [65]], [[5], [65], [20, 65]]]⟩
def k5_0 : Cache := ![(recBits% 11 0x1a1b43285d09a1141e833c4786f05e0324646c85902d45a0ab155aa83c878cf11e1328648c89902b055cab1552a8534a594a29251ca3145198328640b816e2d85a8b415a2b0550a814e2985287a0f01a0328640b816c2d0590ae1582a84007e0f81e0350680c81883005a0800f81e03a0700d819),(recBits% 11 0xd0ea1b42e85509a1141a82bc4786f09e0b23644b5169ad1558aa9549e43c4780ca193324644c81572ac554a714d298528a494828e518a28cc1943205b8b61682b8568aa1522a0538a50f81e83c8780ce1983205e0ba1702d85a0b015c2b05507c0f41e0360680cc1882f05a0841001f03c0700d019),(recBits% 11 0x1a1d43686509a0f419e1bc2782f0192323644c816a2d35a2b41562ab554aa5541e33c2780c9991320558aa95429a530a514728c330658ca1922e05b8b616a2d0570ad1582a8538a614a1ec3c8780d019c328640bc1742d0590aa1001f83e07a0f01b0340640c41782e05a0881082003a06c0d019),(recBits% 11 0x686d0ca1742283d06788f0de0324646c89902d45a6b4155aaa550790f09e0326644c81582aa550a714d296520a28cc196328640b616a2d0570ad1562a8540a714c2943e07b0f41e43c0680cc1942f05d0b816c2d0580ae1582a84007c0f41e03606a0d0198320600bc170220400780d019)]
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
def z6 : ℕ × Shade := ((recBits% 11 0x1c2748a90d209850260430160090920222418604a0112222418510a11242404588610a210308600a41442804a0921141502804e0640a814), 0)
def d6_0 : Data := ⟨![[(6, 8), (1, 7), (2, 1), (8, 5), (7, 6)], [(7, 2), (8, 6), (1, 4), (5, 1), (6, 5)], [(4, 8), (3, 2), (0, 6), (8, 1), (7, 7)], [(0, 5), (3, 1), (8, 2), (2, 4), (5, 3)]], ![[[68], [10, 68], [68, 258]], [[96], [18, 96], [96, 258]], [[9], [17]], [[5], [36]]]⟩
def k6_0 : Cache := ![(recBits% 11 0xd0ea1942a84d07a0d415e1bc2782c8d91321640b4968ad0556aa954aa83c878cf11e132864cc89572aa538a694c292520a3946196328648c81702d45a0ae15a2b0548a814e2943e07b0f41e43c0680ce1902e85c0b41642c0570ac1542003f07a0f01b0340640c41802f05c0881081e03a0700d019),(recBits% 11 0x1a1d43685509a1141e82bc3784f0592322642b4d692d1558aad549e23c2648c89902ae558aa14d296528a414628a330650c816c2d45a0ae1562a8548a714c2943e07b0f41e43c0680ce198328640bc1742d0590b015c2b04007e0f81e83c06a0cc190310600bc1702d0440840f81d03806c0d019),(recBits% 11 0xd0ea1942e85509a0d415e1bc2782f0191b22642c8169ad25a2aad552a83c878cf11e0328648c89582ae554aa14e29a530a594a292520a314519832c640b816e2d85a8b415c2b4560ab1502985287c0f61e8338660ca1782e85b0b21602003f07c0f01b0350680c8188300440841001e03a0700d019),(recBits% 11 0xd0da1742a84d08a0cf0de13c1780c8d91321640b5169ad25a2ab1552a83c6784f0194326648c81582ac554aa14e29a530a594a29251ca30cb1943205b0b515a2b0558aa15029c5307b0f41e0340660ca1902f05d0b816c2d0590b01582003e0780d81a8340620c01782203e0780d81a)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x708d22a4330a60cc081101d81301600a05402424828891020e3044448810a2104104808b10c210300520a0124228440660a41402604a0900b015), 1)
def d7_0 : Data := ⟨![[(1, 7), (8, 0), (5, 6), (0, 2), (2, 4)], [(7, 8), (5, 2), (8, 4), (0, 0), (1, 6)], [(8, 3), (6, 2), (3, 4), (7, 0), (4, 8)], [(6, 8), (2, 7), (3, 2), (8, 5), (4, 4)]], ![[[5], [6], [6, 33]], [[34], [257], [18, 257]], [[80], [10, 80]], [[12], [20]]]⟩
def k7_0 : Cache := ![(recBits% 11 0xd0ea1b43284d07a0af11e1bc2782c9191b21640b5169ad15a0ab155aaa552aa0f19e13c0650c999232055cab1552a8538a694c296524a394628a330658c816e2d45a0ae15a2ac548a614a1f03d87a0f21e0338660ca1902f05c0b61642b8560aa0fc1f03d0780d81a8340660c41782e0420800d019),(recBits% 11 0x686d0ba15426833c4786f09e0b24646c8969ad25a2ab155aaa552790f19e0328648c89902b055cab1552a8534a614b294524a394628a330650c81702dc5b0b415a2b0548a714a1f03d87a0f21e0340670cc1943205d0b81682c8570ac1542003f07c0f41a8340660c81882f05c0b41001f03c06c0d019),(recBits% 11 0x1a1d4368650ba1141e833c4784f0192322642b4968ad0558aa5541e43c6780c91902b055cab14e29a530a514929051ca28cc1923205c0b716c2d45a0ad1582ac550a915029c530a50f61e43c0670cc1943205d0b81682c0570ac0fc1e83c06c0d4198310600b81682204007c0f01d03806c0d019),(recBits% 11 0x343a8650ba1542683d06788f0de1324646c8990b205a6b4968ad0558aa5541e33c4784c9992322560ab95629c530a594929051ca30cc196324640b816e2d85a0ae15a2b0558a914e2985287b0f21e0330640ba16c2d0580ae1582a84007e0d81a8330640c41802d0440841001e03a0700d819)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y6.B4
