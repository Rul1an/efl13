module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y2.B4
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [67, 140, 304, 448]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z4 : ℕ × Shade := ((recBits% 11 0x3c0b80cc28410460840b504a054023341482103181284504a0112220434860a21402404508910e184300510901182202a04a0580a814), 0)
def d4_0 : Data := ⟨![[(2, 6), (4, 8), (3, 7), (7, 2), (8, 5)], [(1, 2), (6, 1), (0, 6), (2, 4), (8, 7)], [(3, 6), (6, 8), (1, 7), (0, 1), (7, 3)], [(4, 6), (7, 1), (8, 2), (6, 4), (5, 3)]], ![[[20], [20, 40], [20, 264]], [[5], [5, 18], [5, 96]], [], [[96], [18, 96]]]⟩
def k4_0 : Cache := ![(recBits% 11 0xd2ba534a28bd16a2b4368650aa1141e83505648c85902d45a4b414628b514a2543a8650a790f11e13c0650c99902d85acb49682ae558aa8cb1923205c0b716c2d4570ad1582ac548a814e2943e07b0f01a03305e0ba1702d0580ae1541b0350660c81882e05a0881082003e0740e01a),(recBits% 11 0x695d2aa5145a8ad14a1b43285d08a0d41591b22642c816a2d35a4b456828e51aa3145a8950ca14f21e33c464cc91902d85acb51682b0558aa0cc196328648c81702d85a0ae15a2ac548a814c2943e07b0f41e43c0680cc1942f05d0b81642c0560aa0d81a0330620c01702204007c0d019),(recBits% 11 0x34b295529a2f45a8ad14a1d43685509a0f41a82b23642c8169ad25a2b4146a8b514a1d432853c878cf11e032864cc816c2d65a8ac1572ac550660cb1943245c0b616a2d0570ad1562a4538a50f61e83c8680ce198328640bc16c2d0590ae1582a83606a0cc1882f05c0881081f03c0740d019),(recBits% 11 0xd2ca574a28bd15a2943a86d0ba1542684506a0ac8d913205a8b4d6928e51aa314528950ea14f09e0328648c896c2d45a4b41582ac554aa0cb194324640b716c2d0568ac1562a0538a614a1ec3d0790d019c3285e0ba1702c8580ae1581b0340660c81883005c0b41102104007c0f01d03806c0d019)]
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
def z5 : ℕ × Shade := ((recBits% 11 0xf02e0330660421817019212324628c104a07304604c01212404488710c146240450850c41802984a092120220280320600b015), 0)
def d5_0 : Data := ⟨![[(4, 2), (7, 3), (5, 5), (6, 1), (1, 6)], [(0, 7), (8, 1), (3, 6), (2, 5), (6, 2)], [(7, 5), (0, 3), (8, 7), (5, 6), (3, 4)], [(7, 1), (6, 8), (2, 2), (8, 5), (4, 6)]], ![[[130], [36, 130], [96, 130]], [[5], [264], [5, 264]], [[257]], [[20]]]⟩
def k5_0 : Cache := ![(recBits% 11 0x1a594ae95529a3145e8b515a294368650ba1542684507a0d41592323640b5169ad251aa3144a8850ea14f21e13c0650c91912d85a8b41582ac554aa0cc196324640b816a2d0568ab1542a4540a60f81ec3c8680ce1983285d0b816c2c8570ac0d0198320620c01782e05a0841001e03806c0d019),(recBits% 11 0x1a574a28c516a2943a86d0ca1542684507648c8d91321640b5169ad25a2b4146a8c516a2944a8850ea18f19e23c264cc91913205acb49682ac554aa0cc196324640b816c2d0570ad1582ac550a814e2983e0790f01a0330650c81782e85c0b61642c05706c0d4190310600b81102003e0780e81a),(recBits% 11 0x1a574a694518a2f4568a50ea1b42e85508a0ac91913215a6b4968a8e51aa3145a89510a1cf21e13c0650c9992322640b596a2d055cab1552a8328648c81702d85a8b41582ac550a914e2943d87a0f21a0338660ca1902f05d0b61682c8580ae1541a8340660c81802f05a0881082003c0740d819),(recBits% 11 0x1a594a694518a2b4528750ca1542683d06a0ac9191b22642b4d692d151ca3545a89510a1cf21e33c4780c99923205b0b596a2d0560ab95419832c650c81702dc5a8ae15a2b0558aa1522a0530a50f41e43c0670c81742e05b0b41602b85606c0d41a0330620c01782e05a0881081f03c0700d019)]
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
def z6 : ℕ × Shade := ((recBits% 11 0xf02e0330210c2082502a04c0880d01141a414808c918a304148210318228450091911220434510a012221442062096118228440540a40c017), 3)
def d6_0 : Data := ⟨![[(5, 7), (0, 6), (8, 0), (3, 1), (4, 2)], [(8, 2), (6, 0), (1, 4), (2, 6), (7, 1)], [(0, 1), (6, 7), (5, 6), (7, 0), (3, 2)], [(2, 5), (7, 2), (6, 1), (8, 8), (4, 6)]], ![[[9], [17], [9, 36]], [[6], [260]], [[9], [9, 96]], [[80], [80, 160]]]⟩
def k6_0 : Cache := ![(recBits% 11 0x1a594a694518a2f4568a50ea1b42e84d08a0ac9191b22642b4d692d15a0a3946a8c516a2944a8850ea14f21e33c4784c9992322640b616a2d25a0ac1572ac554aa0cc1943245b8b616a2b8568ab1522a05387a0f21e0338650c81742e05b0b41602b8360680c81882d0440800f81e03a0700d819),(recBits% 11 0x69652ba554a68c515a1d43685d09a1141e83323644c85902d35a4b456828d516a294428650a790f19e032864cc91902d85acb51682b0558aa0cc196328648c81702d85a8ae15a2a8548a814e2985287c0f61e43c0680cc1902f05d0b61682c8580ae1582a8360660c81883005e0b40f81e03a06c0d019),(recBits% 11 0x695d2aa534a28c517a2d4568a50ea1b43285509a1141e83324642c816a2d25a2b414728c516a2944a8750c790f19e032864cc91902d65a8b41582ae558aa0cb1923205b8b51682b8558aa1522a05307b0f41e43c0680cc1943205e0ba1702d85a0b21602b8350660c81782e0440841001f03a0700d81a),(recBits% 11 0xd2ca554a694518a2d4568750ca1742a84d07a0cc91913205a6b496828e51aa3144a8850ea14f21e33c2780c99912d85a4b41582ae554660cb1943245c0b716c2b8568ac1562a8548a814e2985287b0f41e43c0670cc1942e05b0b41602b8560aa0d41a0330640c41802f05c0b41102103e0740d81a)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x780cc284508610413813022034055009092020a41281cc19412804808911121c430510a012224043085108188308520a2140240450560980c814), 1)
def d7_0 : Data := ⟨![[(7, 7), (4, 0), (8, 5), (5, 6), (6, 4)], [(8, 0), (4, 8), (5, 2), (3, 3), (2, 4)], [(1, 7), (3, 2), (6, 0), (7, 4), (0, 3)], [(0, 0), (1, 4), (2, 5), (6, 7), (7, 3)]], ![[[144], [68, 144], [96, 144]], [[36], [260], [40, 260]], [[9], [9, 34]], []]⟩
def k7_0 : Cache := ![(recBits% 11 0xd2ca574a68c517a2b4528750da1742a84d06a0ac91913215a8b4d4728c516a254428750c788f09e0326648c816b2d45a4b41562aa550660c91902e05b0b51682b8560aa15229c5307c0f41e0340670cc1782e85c0b41642c0570aa0d81a8340660c81802f05c0b41102104007c0f01d03806c0d019),(recBits% 11 0xd2ca554a68bd16a1d43285d09a1141e83324646c85902d45a6b496828e51aa3145a8a512a2143a853c878cf0194324640b616a2d25a0ab9562aa550660c91902d45a0ae15a2ac548a814c2943e07a0f019c330640bc1742e05a0b21602a8360680c81782e05a0840f81e03806c0d019),(recBits% 11 0x1a594ae95518a2f45a8ad14a1b43285d08a0f41a82b24644c85902d45a4b456828e518a2d43a8650a790f19e13c064cc89902d85acb41582ae554aa0cc196328640b716c2d45a0ae15a2ac540a714c1f03d87a0f01a0338660ca1782e85c0b61602b85506c0d41a02f05a0881082003806c0d019),(recBits% 11 0x1a594aa94d28a3145e8ad14a1b43285509a1141e83323644c85902d35a2b4146a8c514a2143a863c8788f09e0324644c816c2d45a4b41582aa550660cb1923205b8b51682b8568ac15229c5307c0f61e83c8780d01943205e0ba1702d0590b015c2b03606a0d0190310600bc1102103c0740e01a)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y2.B4
