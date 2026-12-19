module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y2.B0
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

def z0 : ℕ × Shade := ((recBits% 11 0xf01e010860940a813011412424828c105a0640a810c11812804888990d14428450092120224440870c61442504808c0981201a0320600b015), 4)
def d0_0 : Data := ⟨![[(8, 5), (4, 3), (5, 1), (7, 0), (3, 6)], [(7, 2), (8, 8), (2, 3), (6, 7), (0, 0)], [(6, 0), (5, 2), (0, 3), (7, 5), (4, 7)], [(8, 7), (1, 1), (6, 5), (2, 0), (3, 3)]], ![[[144], [36, 144], [144, 257]], [[68], [129], [68, 129]], [[129], [96, 129]], [[6], [10], [6, 9]]]⟩
def k0_0 : Cache := ![(recBits% 11 0x34ae95529a3145e8b515a1b43285d09a1141992321640b496828e518a2d4528950ea19429e33c2780ca1933205acb51692d0560ab9562aa550658c91902e05b8b515c2b4550a91502985287b0f41e0340670cc1902f05d0b81642c0570aa0d0198320600bc170220420800f81e03806c0d019),(recBits% 11 0xd2ca574aa8c517a2943a86d0ca1542283d05648c8d913215a8b4d692d151ca354628750c790f11e13c0650c91913205b0b51692d0560aa0cc194324640b816e2d45a0ae15a2ac550a814e2943e07b0f41e0340670ca1782e85c0b61682c0570ac1541a8340660c81802f05c0b41101f03c0700d019),(recBits% 11 0x1a594ae95528a3145e8b515a2943a86d0ca1742a84d08a0d41592322640b4968ad051ca3145a8a50ca14f21e33c464cc91912d85acb51692b055cab155196328640b816c2d0570ad1542a4540a50f61e83c8780ce1983205c0b61682c0560aa0d81a8340660c41702d0420800f81e03a0700d019),(recBits% 11 0x1a574aa94d18a2d4568750da1942684507648c8d91321640b5169ad25a2b414728d518a2944a8850ea18f21e33c2780ca1933205acb49682b0554aa0cb1943245c0b51682b4560aa1522a0538a614a1ec3d0790f01a0330650c81782e85a0b21602b8560aa0d01903005c0b41102003a06c0d019)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x781701e0130a60423825026042815008c10520940a600a112124043c510a1126218310610c01442404608a0a4130240340600a814), 0)
def d1_0 : Data := ⟨![[(4, 3), (7, 4), (6, 6), (8, 2), (5, 7)], [(8, 1), (3, 4), (2, 6), (0, 7), (6, 5)], [(1, 7), (5, 2), (7, 5), (8, 6), (4, 8)], [(6, 2), (0, 1), (2, 7), (7, 8), (1, 4)]], ![[[80], [160]], [[9], [260], [9, 260]], [[130], [20, 130], [36, 130]], [[129], [6, 129], [129, 260]]]⟩
def k1_0 : Cache := ![(recBits% 11 0x69652aa534a28c516a2943a8650ba1341e83505646c896a2d35a4a3946a8a512a1d429e33c2780ca1932d85acb49582ae554aa0cb1923205b8b616a2d0568ac1562a8540a714a1ec3d0790d01983285e0ba1702d8590b01581b0340660c81883005e0b8168220420800f81e03a0700d81a),(recBits% 11 0x34b295d2aa3145e8750da1942e84d07a0cc9191b22642c816a2d35a4b456828e51aa2d4528950ea19429e33c4784c99923205acb51682ae554aa0cc1963205c0b716a2d0570ad1582ac550a914e2943e07a0f01a0338650c81782e85c0b61642b05506c0d41a03205e0b41081f03c0740d019),(recBits% 11 0x34aa94d28a3145a8ad14a1d43285d09a0f41a82b24646c8169ad15a0a3945a89510a14f21e33c4780c9992322640b616b2d45a4b41582ae558aa954198328640b716c2d0570ad1582a4540a714a1ec3d0790ce1983205d0b816c2b8560aa0d81a8340620c01702d0440840f81d03806c0d019),(recBits% 11 0x34b295529a5145e8ad14a1b43285d0aa1342283d05648c8990b205a8b4968ad0518a2d4528950e790f19e2326648c896c2d65a8b49582ae554660cb194324640b816a2d0568ac1562a8540a714a1f03d8790f01a0338650ba1702d0590b015c2a8350680cc1883005e0b41081f03c0740e019)]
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
def z2 : ℕ × Shade := ((recBits% 11 0xf02e03c021041182102e03405504a0520a3246082102a04302600a0122242434510a114024045086108188298490901182284404e0680c816), 1)
def d2_0 : Data := ⟨![[(3, 2), (6, 4), (8, 5), (0, 0), (7, 8)], [(3, 3), (6, 8), (2, 2), (1, 5), (7, 4)], [(7, 0), (8, 4), (4, 5), (2, 7), (5, 2)], [(4, 6), (1, 7), (5, 8), (6, 5), (8, 2)]], ![[[9]], [], [[144], [5, 144], [144, 260]], [[258], [72, 258]]]⟩
def k2_0 : Cache := ![(recBits% 11 0x69652ba534628bd15a2943685d0aa1341a82b23644c85902d35a4b4546a8c516a2943a8650a790f19e23c0650c99923205b0b596a2b0558aa0cc196328648b816e2d85a8b415c2b4560aa1522985287c0f61e8338660ca1902f05d0b816c2d0590ae1582a8360680cc1782e0440841001f03c0740d819),(recBits% 11 0x69652ba554a68c517a2b43a8650aa1342283d06a0ac8d91321640b4d68ad0518a2d4528850ea18f21e33c4650c99923205b0b596a2b055caa0cc196328648b816e2d45a0ac1562a8548a714c2943d87a0f21a0338640bc1702d8590b015c2b05506c0d0198310600bc1101f03c0700d019),(recBits% 11 0xd2ca574aa94518a2d4528750da1942a84d08a0f41591b22642b4d68a8e51aa3145a89510a1d431e33c4784f0194326644c816c2d65a8b49682b0558aa8ca1923205b0b51682b4560aa1502985287c0f61e0340650c81782e85b0b41642b05506c0d41a0330620c01782e05a0881001f03c0740d819),(recBits% 11 0x34ae95529a5145e8b515a2943685508a0f41992323642b4d692d151ca354628a512a2143a8650a790f09e0328648c896c2d45a4ac1562aa550660cb1902e05b8b51682b8568aa1522985287c0f61e83c8680ce1942f05d0b81642c05706c0d41a0320620c01702d0440841001d03806c0d019)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x3c07804c38450820940448490520230414821031812845049110e21a430510a11402484888a10c210308520a01201482804c0940c817), 0)
def d3_0 : Data := ⟨![[(8, 2), (6, 8), (5, 1), (7, 6), (2, 3)], [(0, 3), (1, 6), (8, 7), (6, 5), (7, 8)], [(5, 3), (4, 4), (1, 8), (8, 6), (0, 2)], [(7, 2), (3, 8), (4, 3), (2, 7), (6, 1)]], ![[[36], [96]], [[130], [130, 257]], [[34], [9, 34], [34, 257]], [[24], [144], [72, 144]]]⟩
def k3_0 : Cache := ![(recBits% 11 0x69652ba554a68bd16a2b43a86d0ca1742684506648c85902d45a4b456828e518a2d4528950ea19429e43c6650c91902d85acb51682ae558aa0cc196324640b51682b8568ab1542a4540a614a1f03d87a0f219c330650c81782e85b0b41642c0570ac1541a8340660c81882f05c0b41082003e0700d819),(recBits% 11 0xd2ca534a28c517a2b4528750da1542684506646c8990b205a6b456828c514a2143a863c8788f09e0328648c816c2d45a4b41582ac554aa0cc196324640b816e2d85a0ae15a2b0550a914e2983e07b0f41e43c0680cc1943205e0ba1702d0590b015c2b03606a0d01883005e0881082003c0700d81a),(recBits% 11 0x1a594aa94d28a3145a8a50ea1742a83d06a0ac9191b22642b5169ad25a0a3946a8b514a2143a853c6788f0994324640b616b2d45a0ac1572ac554aa0cc196328648b816c2d4570ad15029c5307b0f41e0340670cc1902f05d0b41602b85506c0d41982f05c0b41081f03c0700d019),(recBits% 11 0xd2ca574aa94518a2d4568a50ea1b43285d0aa1141e83505648c8d913215a8b454728d518a2d44a8850ea18f19e23c264cc89902d65a8b41562aa550660ca1902e05b0b51682b8568ac1562a8548a814e2985287c0f61a0328640ba16c2d0590b01582a83606a0c81883005e0b41102003e0740d819)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y2.B0
