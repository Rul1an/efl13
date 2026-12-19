module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B0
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

def z0 : ℕ × Shade := ((recBits% 11 0x6c142182702604404600a0940a23422841069422824c89810b20a410618a114024043085108188308600a2120230440540a41301a0320600b015), 1)
def d0_0 : Data := ⟨![[(4, 4), (5, 2), (7, 5), (2, 0), (8, 7)], [(1, 4), (8, 5), (0, 0), (6, 2), (7, 7)], [(6, 0), (8, 6), (7, 4), (1, 5), (4, 3)], [(5, 5), (6, 7), (3, 0), (2, 4), (0, 8)]], ![[[20]], [], [[80], [258]], [[9], [33]]]⟩
def k0_0 : Cache := ![(recBits% 11 0x695d2aa5145a8ad14a1b43285d0aa1141e83505788f0de0bc0648c8d902ac556aa55429852aa50ca193324644a714d29852ca514929051ca31451e83cc790cc196328640b816c2d0570ac1542a0538a50f61e83c8680cc1782e85c0b61642c05606c0d41a0330640c41802f05c0800f81e03a06c0d019),(recBits% 11 0x1a594aa94518a2f45a8a50ea1b43284d08a0af09e0bc0646c8990b20556aa954aa852ea594aa94328648c899029c530a594928c5147a0f31e43c4780cc196328648c81702dc5b0b51682b8568ab1502985287b0f41e43c0680cc1943205e0ba1702d8590b01541b0350680cc1883005c0841001f03a0700d019),(recBits% 11 0xd2ca574aa94518a2f45a8a50ca1542684507a0af11e1bc1648c8d902ac556aa55429752aa50c999229c530a594828e518798f21e23c0658ca1923205c0b716c2d45a0ae1582ac548a814e2985287b0f41e43c0670cc1943205c0b61682b8560aa0d81a0320620c01702d0440800f81e03a0700d819),(recBits% 11 0x69652ba534a28b515a2943a86d0ca1742a84507a0d415e23c3784f0192323644c8555aa9550a614b295528650c9992320534a614a29051ca28f31e43c4660cb1922e05b0b515c2b4558a814e1f03d8780d0198328640bc1742e05b0b41602b85606c0d41983205c0b41102003c06c0d019)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x390b20e40b056061141081701a0230150488910a124205009893021441c610c0146220428840c214c2504908c0a8140240320580a814), 1)
def d1_0 : Data := ⟨![[(8, 3), (5, 2), (3, 0), (6, 7), (2, 4)], [(0, 2), (7, 3), (1, 7), (2, 6), (8, 0)], [(6, 0), (8, 2), (7, 8), (4, 3), (3, 7)], [(5, 7), (1, 3), (4, 0), (0, 6), (6, 5)]], ![[[36], [264], [192, 264]], [[5], [6]], [[24], [192], [24, 65]], [[18], [33], [48]]]⟩
def k1_0 : Cache := ![(recBits% 11 0x1a574a68bd16a2b43a86d0ca1742684507a0cf11e13c0646c89902ac556aa55429752ca554a194324644c814c296528a494728c5147a0f31e43c0660cb1902dc5a0ae15a2b0550a915029c3e07b0f019c330650c81782e85c0b61682c0570ac1541b0350660c81883005c0b41082003c06c0d019),(recBits% 11 0x695d2aa534a28b515a2943685d0aa1141e833c4786f0992323644c81562aa550a614b29432864cc9191320538a694b294524a414728c3d0798f21e23c0660cb194324640b616a2d0570ad1562a8548a814e1f03d87a0f21a0330650c81782d85a0b21602b85606c0d4198320620c01782e04407c0e81a),(recBits% 11 0x695d2aa514628bd16a2943a86d0aa1342283d05788f0d92323642c8155aa9550a614ba95528650c919129c534a614b292520a30f41e43c4780cb1923205c0b716c2d4570ad1582ac550a914e2985287a0f01a0328640bc1702d85a0b215c2b05506a0d0198320600bc1702d0440841001e03806c0d019),(recBits% 11 0x34b295d2aa534a28c517a2d4568a50ea1b43285507a0d415e1bc2782f0192323644c85562aa552aa14ba9652aa50c9991320534a614a28e518a28f31e2330658ca1922e05b8b515c2b4560a914e1f03d8790f01a0338650c81782d0590ac1541a8340640c41782e05a0881082003c0740d81a)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x721641b070860941080b011412214408450720c28250099131260428820c0144284488901121883004a0921202282804c0680c817), 0)
def d2_0 : Data := ⟨![[(1, 8), (0, 6), (8, 1), (7, 7), (2, 4)], [(8, 4), (6, 2), (5, 5), (4, 8), (0, 7)], [(1, 3), (8, 7), (6, 5), (2, 1), (7, 8)], [(4, 4), (3, 8), (5, 7), (6, 6), (7, 1)]], ![[[5], [6]], [[17], [17, 160], [17, 260]], [[260], [136, 260]], [[40], [48], [160]]]⟩
def k2_0 : Cache := ![(recBits% 11 0x1a594ae94d28a2f4568a50ea1b42e84d08a0af11e13c1780c8990b20558aa954aa852ca554a194326648c899029a530a59492905147a0f31e23c0660cb1943205b8b616a2d0570ad1582ac548a814e2943e07b0f41e43c0670cc1943205e0b816c2c8580ae1541b0350660c01782d0420800e01b),(recBits% 11 0x34b295d2aa3145e8ad0ea1b43285d08a0f419e23c3784f0192323642ab155aaa552aa14c29752ca50ca192320538a694c29051ca28f41e23c0660cb1923205c0b716a2d0570ad1542a0530a50f81e43c0680cc1943205c0b61682b85506c0d41a0330640c01782e0440841001f03c06c0d019),(recBits% 11 0xd2ca574aa94518a2943a86d0ca1342283bc3782f0191b22642c8155aaa552a594aa9432864cc894e29a52ca494628a3d0790f11e0330658ca1923205c0b616a2b8568ac1562a4540a714c2943e07b0f21e0340660ca1902f05d0b81642c0570ac1541b0340660c41802f05c0b41102003e06c0d019),(recBits% 11 0x1a594ae95528a3145e8b515a2943a86d0ca1742a84d08a0f41a82bc2782f0191b21556aa95429752ca554a194324644a714c29651ca31451e63c4660c81702dc5a8b415c2b4558aa1522a0530a50f81ec3d0680ce1983285e0ba16c2c8580ae1581a8340640c41802f0440800f81e03a0700d819)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x3906c142382304205409811011802834448851020e41a50c9913020c414820c218230049091114220428600a41242402a04a0900c017), 0)
def d3_0 : Data := ⟨![[(1, 2), (0, 5), (6, 6), (7, 3), (2, 7)], [(8, 5), (3, 2), (4, 6), (6, 3), (5, 1)], [(7, 4), (5, 3), (4, 5), (6, 2), (3, 6)], [(2, 2), (8, 6), (0, 4), (1, 8), (7, 5)]], ![[[65], [18, 65]], [[24], [24, 260]], [], [[5]]]⟩
def k3_0 : Cache := ![(recBits% 11 0x1a594ae95529a5145a8ad14a1b43285d09a1141e82bc4782f0192322642c81552a9550a594aa9432864cc899029c534a594828a3cc790f11e0330658ca1923205b8b51682b8568ac1522a05387c0f61e83c8780ce198328640bc1702d8590b015c2a83606a0d01983105e0b41082003e0700d819),(recBits% 11 0x1a594ae95518a2d4568750da1942e84507a0cf09e0bc0646c8990b20558aad552a8530a5d4b295528650c899029c530a594a29251ca31451e63c4780cb1943205b8b51682b4560ab15029c5287b0f01a0338650c81782d85a0b21602b05506c0d41a0320620bc1682104007c0f01d03806c0d019),(recBits% 11 0x695d2aa534a28c517a2d4528750da1942e85509a1141e83505788f09e0b24646c8955aaa552a614ba9652a650c899029c530a594a29251ca31451e83cc780cb1943205b8b61682b8568aa15229c5287b0f21e0340670ca1782e85a0b21602b05506a0d01983005e0b41102104007c0f01d03806c0d019),(recBits% 11 0xd2ca554a28c517a2d43a8650aa1342282bc3784f05e0322642c8155aaa552aa14ba9652a650c9191320538a614b294524a414628a3d0798f21e23c0660cb194324640b816e2d8560ab1542a4540a60f81ec3d0790f01a0338650bc1702d85a0b21602b05506c0cc190310600b81682204007c0e81a)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B0
