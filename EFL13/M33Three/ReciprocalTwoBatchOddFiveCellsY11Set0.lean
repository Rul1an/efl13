module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y11.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [148, 224, 296, 336, 386]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z0 : ℕ × Shade := ((recBits% 11 0x382b04d42943042034044a29411020640a810911202244448810920e308608c01242404408510818c250480880c81482804c0940d815), 1)
def d0 : Data := ⟨![[(3, 7), (5, 6), (6, 3), (7, 5), (8, 8)], [(1, 7), (4, 2), (6, 6), (7, 4), (8, 0)], [(1, 4), (2, 6), (4, 0), (7, 2), (8, 3)], [(2, 0), (4, 6), (5, 4), (7, 8), (8, 7)]], ![[[72]], [[66]], [], [[48], [6, 48]]]⟩
def k0 : Cache := ![(recBits% 11 0x68bd16a2b45283d06a0aab1552a9512a1d4316c2d2560ab95529c534a594a290518a28f41e63c85c0b61682b8568ac1542a4540a50f61e83c85e0b816c2d0590b015c2b0550800fc1f03d06c0d4198310600bc1082003e0780e81c0360680c8130240440800f),(recBits% 11 0x345e8b515a2942283d06a0aab1552a9550a2543a862d85acb49682b055caa94e29a524a414628a3d0798f21702dc5b0b51682b8568ac1562a4540a714c2943e07b0f41e02f05d0b81642c0570aa1001f03d0780d81a8340660c41802e05a0881082003e0740e01b03204808810),(recBits% 11 0x68bd16a2942283d06a0aab1552a9550a2543a8650a5b0b596a2d25a0ac1572ac550a714c296524a414728c5147a0f31e23c05c0b716c2d0570ad1582ac540a714c2943e07b0f21e02f05d0b61642c0560aa1001f83e06a0d0198310600bc168220420800e81b03204c09010),(recBits% 11 0x68bd16a2b42283d06a0aab1552a9550a1d432852d85acb51692d055cab15529c534a614b294524a394628a3cc780b816e2d4570ad1562a8548a814c2943e07a0f01782e85c0b41642c0570aa1001f83d06c0d41a0330640c41802f05a0881001f03a0700d81a02604808810)]
theorem table0 : correct roots z0.1 d0 k0 = true := by decide +kernel
theorem single0 : fast roots z0.1 z0.2 d0 k0 1 = true := by decide +kernel
def q0 := quick z0.1 z0.2 d0 k0 2
theorem step0_0 : (pairRows.take 40).all q0 = true := by decide +kernel
theorem step0_1 : ((pairRows.drop 40).take 40).all q0 = true := by decide +kernel
theorem step0_2 : ((pairRows.drop 40).drop 40).all q0 = true := by decide +kernel
theorem double0 : fast roots z0.1 z0.2 d0 k0 2 = true := by
  change pairRows.all q0 = true
  apply joinRows 40 step0_0
  apply joinRows 40 step0_1
  exact step0_2

theorem tray0 : OddFour.Cells.check roots z0.1 z0.2 d0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table0 single0 double0
theorem pass0 : certifyFull roots z0.1 z0.2 d0 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray0,by decide +kernel⟩
theorem ready0 : readyFull (base roots) (OddTwo.Small.colour z0.1) z0.2 := wordFull lab tri pass0
def z1 : ℕ × Shade := ((recBits% 11 0xe0aa8128602c044a494511a0524444888910212418820c21802404488810c214310610c012c230310600a00d01802e0380680c), 1)
def d1 : Data := ⟨![[(1, 0), (3, 6), (4, 2), (7, 3), (8, 7)], [(2, 4), (5, 8), (6, 3), (7, 5), (8, 6)], [(1, 6), (4, 0), (5, 7), (6, 8), (8, 5)], [(3, 5), (4, 3), (6, 6), (7, 7), (8, 8)]], ![[[24], [24, 34]], [], [[18], [48], [48, 66]], [[24], [136]]]⟩
def k1 : Cache := ![(recBits% 11 0x68bd16a2b41e83505558aa95428950ca14b616b2d45a0ab9562aa550a714d296524a414728c5147a0f31e23c05c0b716c2d45a0ae1582ac548a814e2943d8780bc1742d8590b01582a84007c0f01b0350680c41802f0440841001f03a0700d81a03204808810),(recBits% 11 0x345e8b515a1141a82aac554aa144a8750ca14b616b2d2560ab95529c534a594a292518a28f41e43c05c0b716c2b8568aa15029c5287c0f61e83c8780bc1742e05a0b21602b8560800fc1e83606a0d0198320620c01782e05a0881001f03a0700d8130240440800f),(recBits% 11 0xd17a2d45284507a0d415562aa552aa144a8850ea194296c2d45a4b41582aa550a714c29651ca31451e63c05c0b716a2d0570ad1562a4540a60f81ec3c05e0b81642c0570aa1001f83e07a0f01b0350680cc1883005e0b41082003e0740d81a03204c09010),(recBits% 11 0x68bd16a2b45284507a0aaa954a8950ea194296c2d65a4ac1552a8538a694b294524a41461e83cc790b816e2d85a8b415c2b4560aa1522a0530a50f81e82e85c0b41642c0570aa1001f83e06c0d41a0330620c01782e0440841001f03806c0d0190260440800f)]
theorem table1 : correct roots z1.1 d1 k1 = true := by decide +kernel
theorem single1 : fast roots z1.1 z1.2 d1 k1 1 = true := by decide +kernel
def q1 := quick z1.1 z1.2 d1 k1 2
theorem step1_0 : (pairRows.take 40).all q1 = true := by decide +kernel
theorem step1_1 : ((pairRows.drop 40).take 40).all q1 = true := by decide +kernel
theorem step1_2 : ((pairRows.drop 40).drop 40).all q1 = true := by decide +kernel
theorem double1 : fast roots z1.1 z1.2 d1 k1 2 = true := by
  change pairRows.all q1 = true
  apply joinRows 40 step1_0
  apply joinRows 40 step1_1
  exact step1_2

theorem tray1 : OddFour.Cells.check roots z1.1 z1.2 d1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table1 single1 double1
theorem pass1 : certifyFull roots z1.1 z1.2 d1 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray1,by decide +kernel⟩
theorem ready1 : readyFull (base roots) (OddTwo.Small.colour z1.1) z1.2 := wordFull lab tri pass1
def z2 : ℕ × Shade := ((recBits% 11 0xe0aa83502514a1941046034054a494511a0540848890912220424838c3120228440850c4110188300500981201b02c0380680c), 8)
def d2 : Data := ⟨![[(4, 2), (5, 6), (6, 7), (7, 1), (8, 5)], [(1, 6), (2, 0), (5, 4), (6, 1), (7, 5)], [(1, 3), (3, 2), (4, 5), (7, 7), (8, 0)], [(3, 0), (4, 7), (6, 4), (7, 2), (8, 1)]], ![[], [[34], [36], [68]], [[18]], [[24], [24, 260]]]⟩
def k2 : Cache := ![(recBits% 11 0xd17a2d45684507a0aab1552a9550a2543a8650a5b0b59682ae554aa14e29a52ca494828c5147a0f31e42e05b0b415a2b0550a915029c3e07b0f41e42f05d0b816c2c8570ac1001f83e07a0f01b0340660c81802f05c0b41102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x1a3145e8b514a1342283d06556aa954aa8510a1d432852d85a8b49562a8538a614b29251ca31451e83cc788f01702d0568ab1522a0530a50f81ec3c8780bc1742e0590ae1582a84007e0f81e0360680cc1802f05c0b4110210400740e01902604808810),(recBits% 11 0x345e8b514a1141e83505558aa95428950ea18b616b2d45a0ac1572aa550a714d298524a414728c5147a0f31e23c05c0b716c2d45a0ae15a2ac548a814e2943e07b0f01742d8590b01582a84007e0f81b0350680c41802d0440841001f03a0700d81a03204c08810),(recBits% 11 0xd16a2b45284507a0d415562aa552a2543a8650a5b0b59692b055caa95429c52ca5149290518a28f41e63c8780b716c2d45a0ae15a2b0558aa15229c530a50f81ec2f05d0b81602b8550800fc1f03d06a0d0198310600bc170220420800f81e03a0700d0190260480880f)]
theorem table2 : correct roots z2.1 d2 k2 = true := by decide +kernel
theorem single2 : fast roots z2.1 z2.2 d2 k2 1 = true := by decide +kernel
def q2 := quick z2.1 z2.2 d2 k2 2
theorem step2_0 : (pairRows.take 40).all q2 = true := by decide +kernel
theorem step2_1 : ((pairRows.drop 40).take 40).all q2 = true := by decide +kernel
theorem step2_2 : ((pairRows.drop 40).drop 40).all q2 = true := by decide +kernel
theorem double2 : fast roots z2.1 z2.2 d2 k2 2 = true := by
  change pairRows.all q2 = true
  apply joinRows 40 step2_0
  apply joinRows 40 step2_1
  exact step2_2

theorem tray2 : OddFour.Cells.check roots z2.1 z2.2 d2 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table2 single2 double2
theorem pass2 : certifyFull roots z2.1 z2.2 d2 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray2,by decide +kernel⟩
theorem ready2 : readyFull (base roots) (OddTwo.Small.colour z2.1) z2.2 := wordFull lab tri pass2
def z3 : ℕ × Shade := ((recBits% 11 0x704e0894704a08c10808e09c0b804a4889102072444848990820a304600921222243084a092120230440600980d01802a0500700d), 0)
def d3 : Data := ⟨![[(1, 8), (3, 3), (6, 4), (7, 1), (8, 2)], [(0, 7), (4, 6), (5, 4), (7, 2), (8, 5)], [(2, 2), (4, 1), (6, 3), (7, 6), (8, 4)], [(1, 4), (4, 8), (5, 1), (6, 5), (8, 6)]], ![[[66], [24, 66]], [[17], [17, 34]], [], [[66]]]⟩
def k3 : Cache := ![(recBits% 11 0x68bd16a2b45283d06a0aab1552a8512a1d4316c2d65a0ac1572aa538a594828c5147a0f31e43c05c0b716c2d45a0ad1582ac548a814e2985287b0f41e02f05d0b816c2c8580ae1582a84007c0f01b0350680c41802d0440841001f03a0700d81902604808810),(recBits% 11 0xd17a2d45684507a0caa954aa8512a1d4316c2d65a8b41582ae558aa95429c534a614b294524a39461e83cc780b816e2d0570ab1542a4540a60f81e83c05e0ba1702c0570800fc1f03d0780d81a8340660c81883005c0841001f03c0740e01b03404c09011),(recBits% 11 0x345e8b515a1141e82aac554aa55428950ea194296c2d25a0ac1572aa538a694a292520a30f41e63c05c0b616a2b8568ac1562a4540a714c2943e07b0f41782e85c0b41642c0570aa1001f83e06c0d41a0330640c01782e05a0881082003e0740e01a0260440800f),(recBits% 11 0xd17a2d4568a508a0d415562aa552aa144a8850ea14b51692d0560ab15429c52ca494728c5147a0f31e02dc5a8b415c2b4558a91502985287c0f61e83c05e0ba1702c8570aa1001f83d0780d81a8340660c41802f05c0881001f03a0700d81a03204808810)]
theorem table3 : correct roots z3.1 d3 k3 = true := by decide +kernel
theorem single3 : fast roots z3.1 z3.2 d3 k3 1 = true := by decide +kernel
def q3 := quick z3.1 z3.2 d3 k3 2
theorem step3_0 : (pairRows.take 40).all q3 = true := by decide +kernel
theorem step3_1 : ((pairRows.drop 40).take 40).all q3 = true := by decide +kernel
theorem step3_2 : ((pairRows.drop 40).drop 40).all q3 = true := by decide +kernel
theorem double3 : fast roots z3.1 z3.2 d3 k3 2 = true := by
  change pairRows.all q3 = true
  apply joinRows 40 step3_0
  apply joinRows 40 step3_1
  exact step3_2

theorem tray3 : OddFour.Cells.check roots z3.1 z3.2 d3 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table3 single3 double3
theorem pass3 : certifyFull roots z3.1 z3.2 d3 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray3,by decide +kernel⟩
theorem ready3 : readyFull (base roots) (OddTwo.Small.colour z3.1) z3.2 := wordFull lab tri pass3
def batch : Palette := [z0, z1, z2, z3]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
end EFL13M33Three.QuadNine.OddFive.Cells.Y11.B0


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y11.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [148, 224, 296, 336, 386]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z4 : ℕ × Shade := ((recBits% 11 0x1a8728a50ca0821019c13814a288902a04244480891092104146109212022c4204808c114188300540a41381a0320600700c), 4)
def d4 : Data := ⟨![[(0, 7), (3, 2), (5, 0), (7, 5), (8, 6)], [(4, 7), (5, 2), (6, 0), (7, 1), (8, 5)], [(2, 6), (3, 1), (4, 5), (5, 3), (7, 8)], [(2, 8), (4, 3), (6, 1), (7, 7), (8, 2)]], ![[], [], [[12], [36], [9, 36]], [[260], [129, 260]]]⟩
def k4 : Cache := ![(recBits% 11 0x68bd16a2b45284507a0cab1552a8512a1d4316c2d45a0ac1572ac554aa14e29a530a594a292520a38f41e63c4780b816a2d0570ad1562a8548a814c1f03d8780bc1742e05b0b41602b8560800fc1f03c06a0d0190310600bc1102104007c0e81c03404c08810),(recBits% 11 0x345a8ad14a1141e83505558aa954aa8512a1d432852d65a4b41582ae554aa14e29a52ca51492905147a0f31e42dc5b0b415c2b4560aa15229c5287c0f61e42f05c0b61642c0570ac1001f83e07a0f01b0350680cc190310600bc1702d0440841001f03a0700d0190240440800f),(recBits% 11 0x68c517a2d42684507a0d41555aaa550a1d432852d85acb41582ae558aa94e29852ca514929051ca31451e83c4780b816a2b0558aa15229c5287c0f61e02f05d0b41642c0560800f81b0350680c01782d0440841001f03a0700d81a0260480800f),(recBits% 11 0xd17a2b42283d06a0aab1552a9550a2543a852d85acb49682b055caa94e29a528a414628a3d0798f21e02e05b8b616a2b8568ac1562a4540a614a1f03d87a0f01782e85a0b21602b8550800fc1f03606a0d0198320620c01782e0440800f81d03806c0d0130240440800f)]
theorem table4 : correct roots z4.1 d4 k4 = true := by decide +kernel
theorem single4 : fast roots z4.1 z4.2 d4 k4 1 = true := by decide +kernel
def q4 := quick z4.1 z4.2 d4 k4 2
theorem step4_0 : (pairRows.take 40).all q4 = true := by decide +kernel
theorem step4_1 : ((pairRows.drop 40).take 40).all q4 = true := by decide +kernel
theorem step4_2 : ((pairRows.drop 40).drop 40).all q4 = true := by decide +kernel
theorem double4 : fast roots z4.1 z4.2 d4 k4 2 = true := by
  change pairRows.all q4 = true
  apply joinRows 40 step4_0
  apply joinRows 40 step4_1
  exact step4_2

theorem tray4 : OddFour.Cells.check roots z4.1 z4.2 d4 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4 single4 double4
theorem pass4 : certifyFull roots z4.1 z4.2 d4 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray4,by decide +kernel⟩
theorem ready4 : readyFull (base roots) (OddTwo.Small.colour z4.1) z4.2 := wordFull lab tri pass4
def z5 : ℕ × Shade := ((recBits% 11 0x382ea154094304203382702e012922244081902912222424829041823004508910e188308480660a8148280480640c01602a0500700c), 6)
def d5 : Data := ⟨![[(0, 2), (5, 4), (6, 8), (7, 1), (8, 7)], [(1, 4), (3, 3), (5, 5), (7, 2), (8, 0)], [(2, 2), (4, 8), (5, 1), (6, 4), (7, 0)], [(2, 5), (3, 4), (4, 7), (6, 1), (7, 3)]], ![[[33], [257], [33, 260]], [[136], [136, 257]], [[36]], [[136], [18, 136]]]⟩
def k5 : Cache := ![(recBits% 11 0x1a2d4568a508a0eab1552a9550a2543a862d85acb49682b055caa95429c534a59492905187a0f31e43c05c0b716c2d0570ad1582a8548a80f81ec3d0790f01782e05b0b41642c0570ac1001f83d0780d41a0330640c41782e0440841001f03c0700d81a02604808810),(recBits% 11 0x345e8b515a2942283d06558aa144a8750ca14b596a2d0560ab9562aa550a714c296524a414728a3d0798f016e2d45a0ae15a2ac548a814c2943e07b0f41e02f05d0b816c2c0570ac1542003f07c0f01b0350680c41802f05a0881082003a0700d81a03204c09010),(recBits% 11 0x34628bd15a1341e83505556aa954aa8510a1d432852d45a4b41582ac554a714c296524a394628a3d0798f016e2d4570ad1562a8548a814a1f03d87a0f01782e85a0b015c2a84007e0f81b0350680cc190310600b8168220420800f81d03806c0d0130240440800f),(recBits% 11 0x1a3145a8ad09a1141e82aab554a2143a8650a5b0b51682b0558aa94e29852ca514728c514798f11e02e05b8b616a2b8568ac1562a8548a814e2985287c0f61e02f05b0b41642c0560aa1001f83e06c0d41903105e0b41082003e0740e01a02604808810)]
theorem table5 : correct roots z5.1 d5 k5 = true := by decide +kernel
theorem single5 : fast roots z5.1 z5.2 d5 k5 1 = true := by decide +kernel
def q5 := quick z5.1 z5.2 d5 k5 2
theorem step5_0 : (pairRows.take 40).all q5 = true := by decide +kernel
theorem step5_1 : ((pairRows.drop 40).take 40).all q5 = true := by decide +kernel
theorem step5_2 : ((pairRows.drop 40).drop 40).all q5 = true := by decide +kernel
theorem double5 : fast roots z5.1 z5.2 d5 k5 2 = true := by
  change pairRows.all q5 = true
  apply joinRows 40 step5_0
  apply joinRows 40 step5_1
  exact step5_2

theorem tray5 : OddFour.Cells.check roots z5.1 z5.2 d5 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table5 single5 double5
theorem pass5 : certifyFull roots z5.1 z5.2 d5 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray5,by decide +kernel⟩
theorem ready5 : readyFull (base roots) (OddTwo.Small.colour z5.1) z5.2 := wordFull lab tri pass5
def z6 : ℕ × Shade := ((recBits% 11 0x1c1550aa0d409452860225044288103205244480891112164186089311021442063092120230440640a4130250480680c015), 0)
def d6 : Data := ⟨![[(2, 3), (4, 4), (5, 7), (7, 8), (8, 5)], [(3, 1), (5, 4), (6, 3), (7, 7), (8, 2)], [(1, 6), (5, 5), (6, 1), (7, 2), (8, 8)], [(2, 7), (4, 6), (6, 2), (7, 5), (8, 3)]], ![[[36], [17, 36]], [[136], [48, 136]], [[34], [66], [48, 66]], [[68], [68, 136]]]⟩
def k6 : Cache := ![(recBits% 11 0x345e8b515a1141e83505558aa954a8950ea194296b2d45a4b41582ae558aa94e29852ca514929051ca28f41e63c05c0b515c2b4558aa1522a05307c0f41e02f05d0b81602b8550800fc1f03606a0d0198320620c01702d0420800f81d03806c0d0130240440800f),(recBits% 11 0x1a2f45a8ad14a1141e832ac552a2543a8650a5b0b59692b055caa95429c534a594a292520a28f31e43c05c0b716c2d0570ad1582a4540a50f81ec3d0790bc1742d85a0b21602b8560aa1001f83e06a0d01983105e0b81102104007c0f01c0360680c8130240440800f),(recBits% 11 0x68bd16a2b45284506a0aab1552a9550a2543a862d85acb41582ae554a694b292520a31451e83c8780b716c2d0570ad1522a0538a50f61e83c8780bc1742e05b0b21602b8550800fc1f03d0780d81a0330620c01782e05a0881082003a06c0d01902604808810),(recBits% 11 0x345e8b515a1141e83505554aa55428950ea14b61692d0560ab94e29a52ca5149290518a28f41e63c05c0b716c2d4570ad1582ac550a814e2985287c0f61e83c05d0b81682c8570aa1001f83e07a0d81a8330640c41802f05c0881001f03a0700d0130240440800f)]
theorem table6 : correct roots z6.1 d6 k6 = true := by decide +kernel
theorem single6 : fast roots z6.1 z6.2 d6 k6 1 = true := by decide +kernel
def q6 := quick z6.1 z6.2 d6 k6 2
theorem step6_0 : (pairRows.take 40).all q6 = true := by decide +kernel
theorem step6_1 : ((pairRows.drop 40).take 40).all q6 = true := by decide +kernel
theorem step6_2 : ((pairRows.drop 40).drop 40).all q6 = true := by decide +kernel
theorem double6 : fast roots z6.1 z6.2 d6 k6 2 = true := by
  change pairRows.all q6 = true
  apply joinRows 40 step6_0
  apply joinRows 40 step6_1
  exact step6_2

theorem tray6 : OddFour.Cells.check roots z6.1 z6.2 d6 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table6 single6 double6
theorem pass6 : certifyFull roots z6.1 z6.2 d6 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray6,by decide +kernel⟩
theorem ready6 : readyFull (base roots) (OddTwo.Small.colour z6.1) z6.2 := wordFull lab tri pass6
def z7 : ℕ × Shade := ((recBits% 11 0x1c1150aa0d4094528202c0470294928a224428809111320c414608c012422c4204a08c1101802a05209c0c81802a0380680c), 0)
def d7 : Data := ⟨![[(2, 7), (4, 8), (5, 6), (7, 3), (8, 2)], [(3, 3), (4, 2), (5, 7), (7, 5), (8, 8)], [(0, 4), (1, 2), (2, 5), (6, 1), (8, 6)], [(1, 5), (4, 1), (6, 3), (7, 8), (8, 4)]], ![[[48], [5, 48]], [[48], [136]], [[5], [65], [6, 65]], [[18], [18, 68]]]⟩
def k7 : Cache := ![(recBits% 11 0x1a2f45a8ad07a0d415562aa552a2543a8650a5b0b596a2d25a0ac1572ac538a694c296528a494828c5147a0f01702dc5a8ae15a2a8548a814c2943e07b0f41e02f05d0b81682c8580ae1542003f07c0f41b0350660c81883005e0b41102003e0700d81a02604808810),(recBits% 11 0xd17a2d4568a508a0f419562a9512a1d432852d85acb51692ae558aa95429c534a614b294524a414728c5147a0f31702dc5a8b415a2ac550a91502985287c0f61e82f05d0b81682c8570aa1001f83e07a0d81a8340660c01782e0440841001f03a0700d8190260480800f),(recBits% 11 0x68bd15a2942283d06558aad552a9550a254428750c5b0b51692b0554aa14e298528a39461e83cc790f11e02e05b8b515c2b4560aa15229c5307c0f61e83c8780bc1742e0590b01582003d0780d41a0320620c01782e0440840f01d03804c09011),(recBits% 11 0x345e8b515a2942283505558aa954aa8512a1d432852d65a4b41582aa550a714d296524a414628a3d0798f016e2d85a8b415c2b0558a915029c5287c0f61e83c05d0b81642c0570800fc1f03c06c0d41a0330620bc1702d0440840f81d03806c0d01902604808810)]
theorem table7 : correct roots z7.1 d7 k7 = true := by decide +kernel
theorem single7 : fast roots z7.1 z7.2 d7 k7 1 = true := by decide +kernel
def q7 := quick z7.1 z7.2 d7 k7 2
theorem step7_0 : (pairRows.take 40).all q7 = true := by decide +kernel
theorem step7_1 : ((pairRows.drop 40).take 40).all q7 = true := by decide +kernel
theorem step7_2 : ((pairRows.drop 40).drop 40).all q7 = true := by decide +kernel
theorem double7 : fast roots z7.1 z7.2 d7 k7 2 = true := by
  change pairRows.all q7 = true
  apply joinRows 40 step7_0
  apply joinRows 40 step7_1
  exact step7_2

theorem tray7 : OddFour.Cells.check roots z7.1 z7.2 d7 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table7 single7 double7
theorem pass7 : certifyFull roots z7.1 z7.2 d7 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray7,by decide +kernel⟩
theorem ready7 : readyFull (base roots) (OddTwo.Small.colour z7.1) z7.2 := wordFull lab tri pass7
def batch : Palette := [z4, z5, z6, z7]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready4
  · exact ready5
  · exact ready6
  · exact ready7
end EFL13M33Three.QuadNine.OddFive.Cells.Y11.B4


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y11.B8
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [148, 224, 296, 336, 386]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z8 : ℕ × Shade := ((recBits% 11 0x1c15506a04a294304a08405704e05c025144681902122240424820c212224044087094124230450880c01482804c06c0b015), 2)
def d8 : Data := ⟨![[(4, 1), (5, 5), (6, 4), (7, 0), (8, 8)], [(3, 7), (4, 5), (5, 0), (7, 6), (8, 1)], [(1, 5), (2, 4), (4, 8), (7, 3), (8, 7)], [(0, 3), (1, 7), (6, 6), (7, 1), (8, 0)]], ![[[48], [48, 136]], [[24]], [[6], [260], [136, 260]], [[3], [65]]]⟩
def k8 : Cache := ![(recBits% 11 0x345e8b514a1141e83505554aa55428950ea14b616b2d0560aa95429c534a594a292520a30f41e62e05b8b61682b8568ac15029c5287c0f41e42f05d0b816c2c8580ae1582003f07c0f41b0350680cc190310600b81682104007c0f01d03806c0d0190260440800f),(recBits% 11 0x345e8b514a1141e83505558aa954a8950ea14b616b2d4560ab9552a8538a694c296528a414728c5147a0f31e02e05b8b51682b4558aa1522a0530a50f81ec2f05c0b41642c05707e0f81e83606a0d0198310600bc170220420800f81e03a06c0d0190260480800f),(recBits% 11 0x68bd16a1141e83505558aa55428950ea18b616b2d45a4ac1572ac550a714d29852ca494828e518a28f41e63c05c0b61682b8568ac1562a4540a614a1f03d8790f01782e85b0b01582a84007e0f81e0360680cc1883005e0b41102103a0700d81902604808810),(recBits% 11 0x1a2f45a8ad14a1141e832ac554aa55428950ea18b616b2d25a0ab9552a8538a694a2925187a0f31e43c4780b816e2d85a8ae1582a8548a814e2983d87a0f21e02f05d0b41642c0570800f81e83c06c0d41a0310600bc170220420800f01d03806809011)]
theorem table8 : correct roots z8.1 d8 k8 = true := by decide +kernel
theorem single8 : fast roots z8.1 z8.2 d8 k8 1 = true := by decide +kernel
def q8 := quick z8.1 z8.2 d8 k8 2
theorem step8_0 : (pairRows.take 40).all q8 = true := by decide +kernel
theorem step8_1 : ((pairRows.drop 40).take 40).all q8 = true := by decide +kernel
theorem step8_2 : ((pairRows.drop 40).drop 40).all q8 = true := by decide +kernel
theorem double8 : fast roots z8.1 z8.2 d8 k8 2 = true := by
  change pairRows.all q8 = true
  apply joinRows 40 step8_0
  apply joinRows 40 step8_1
  exact step8_2

theorem tray8 : OddFour.Cells.check roots z8.1 z8.2 d8 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table8 single8 double8
theorem pass8 : certifyFull roots z8.1 z8.2 d8 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray8,by decide +kernel⟩
theorem ready8 : readyFull (base roots) (OddTwo.Small.colour z8.1) z8.2 := wordFull lab tri pass8
def z9 : ℕ × Shade := ((recBits% 11 0xe09a812865041280d01602382702e012925044681091121226424840c1124244450861081883086008e0a8140260300540700d), 1)
def d9 : Data := ⟨![[(1, 8), (4, 6), (6, 2), (7, 3), (8, 5)], [(2, 7), (4, 3), (5, 0), (7, 4), (8, 8)], [(1, 7), (2, 3), (6, 4), (7, 0), (8, 6)], [(0, 3), (3, 2), (4, 4), (6, 5), (7, 6)]], ![[[66]], [[260], [18, 260], [48, 260]], [[66], [260], [18, 260]], [[9], [72], [17, 72]]]⟩
def k9 : Cache := ![(recBits% 11 0x1a2f45a8ad14a1141e83505558aa954a8950ea194296c2d65a0ac1572aa538a5949290518a28f41e63c05c0b716c2d0570ad1582ac540a714c2943e07b0f41e02f05d0b81642c0570800fc1f03d0780d41a0330620c01782e05a0881082003e0740e01a03204c09011),(recBits% 11 0x345a8ad08a0f419552a9550a2543a8650a5b0b596a2d25a0ab9562aa538a694c294524a414628a3d0798f01702dc5a8ae1562a8548a814c2943e07b0f41782e85a0b015c2a84007e0f41b0350680cc1903105e0b8168220420800f81d03806c0d0130240440800f),(recBits% 11 0xd17a2942283d06558aa954aa8512a1d432852d65a4b41582ae550a714d292518a28f41e63c8788f016e2d85a0ae15a2ac548a814e2985287c0f61e83c85e0b816c2c8580ae1582a84007c0f01b0350680cc1883005c0b4110210400740e01b03204808810),(recBits% 11 0x68c517a2b45284d08a0f41955aaa550a2143a862d45a0ac1562aa550a714c296524a39461e83cc780b716c2d45a0ae15a2ac550a914e2983e07b0f01782e85b0b41642c0560800fc1f03c06c0d0190310600881082003e0780e81c03604808810)]
theorem table9 : correct roots z9.1 d9 k9 = true := by decide +kernel
theorem single9 : fast roots z9.1 z9.2 d9 k9 1 = true := by decide +kernel
def q9 := quick z9.1 z9.2 d9 k9 2
theorem step9_0 : (pairRows.take 40).all q9 = true := by decide +kernel
theorem step9_1 : ((pairRows.drop 40).take 40).all q9 = true := by decide +kernel
theorem step9_2 : ((pairRows.drop 40).drop 40).all q9 = true := by decide +kernel
theorem double9 : fast roots z9.1 z9.2 d9 k9 2 = true := by
  change pairRows.all q9 = true
  apply joinRows 40 step9_0
  apply joinRows 40 step9_1
  exact step9_2

theorem tray9 : OddFour.Cells.check roots z9.1 z9.2 d9 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table9 single9 double9
theorem pass9 : certifyFull roots z9.1 z9.2 d9 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray9,by decide +kernel⟩
theorem ready9 : readyFull (base roots) (OddTwo.Small.colour z9.1) z9.2 := wordFull lab tri pass9
def z10 : ℕ × Shade := ((recBits% 11 0x382a514a082504602c0470294111a0640a810909202264288490820c304600921222404588610a188248470620a8148190300580a00c), 3)
def d10 : Data := ⟨![[(4, 6), (5, 4), (6, 1), (7, 0), (8, 7)], [(1, 0), (4, 7), (5, 1), (6, 6), (7, 5)], [(2, 0), (3, 7), (4, 5), (7, 6), (8, 2)], [(0, 2), (3, 1), (5, 0), (6, 5), (8, 8)]], ![[], [[66]], [[12], [260], [24, 260]], [[9], [9, 68]]]⟩
def k10 : Cache := ![(recBits% 11 0x345e8b515a1141e83505558aa954aa850ea194296c2d65a4b41582ae554aa14d296528a494828a3d0798f216e2d85a0ae15a2b0550a915029c3e07b0f41782e85c0b61642c0570ac1001f83e07a0f01b0350680cc1882f05c0b41102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x1a3145a8ad14a1342283d06a0aaad552a9550a2143a852d85a8b49682b0558aa95429c530a494728c5147a0f31e02e05b8b415c2b4558a914c2943e07b0f41e02f05d0b81642c0570aa1001f83e07a0f01b0340660c41802f05c0881082003e0700d81a03204c09010),(recBits% 11 0x345a8ad08a0f41a82aac554aa144a8750a5b0b596a2d0560ab9562aa538a694c294524a414728c5147a0f31e23c05c0b716c2b8568ac1562a8548a714c2943e07b0f01742d85a0b21602b05507e0f81b0340640c41802f0440841001f03a0700d0130240440800f),(recBits% 11 0x1a2f45a8ad14a1141e832ab554aa144a8850ea18b616a2d0558aa95429c530a594a29251ca30f41e63c4780b816e2d45a0ad1562a8548a814c1f03d87a0f01782e85c0b61602b8560800fc1f03606a0d0190310600881082003e0780e81b03404c09011)]
theorem table10 : correct roots z10.1 d10 k10 = true := by decide +kernel
theorem single10 : fast roots z10.1 z10.2 d10 k10 1 = true := by decide +kernel
def q10 := quick z10.1 z10.2 d10 k10 2
theorem step10_0 : (pairRows.take 40).all q10 = true := by decide +kernel
theorem step10_1 : ((pairRows.drop 40).take 40).all q10 = true := by decide +kernel
theorem step10_2 : ((pairRows.drop 40).drop 40).all q10 = true := by decide +kernel
theorem double10 : fast roots z10.1 z10.2 d10 k10 2 = true := by
  change pairRows.all q10 = true
  apply joinRows 40 step10_0
  apply joinRows 40 step10_1
  exact step10_2

theorem tray10 : OddFour.Cells.check roots z10.1 z10.2 d10 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table10 single10 double10
theorem pass10 : certifyFull roots z10.1 z10.2 d10 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray10,by decide +kernel⟩
theorem ready10 : readyFull (base roots) (OddTwo.Small.colour z10.1) z10.2 := wordFull lab tri pass10
def z11 : ℕ × Shade := ((recBits% 11 0x1c158270454094528602a51444819029212404488890920c3084988a110218428840c6124240460880c8180240340540a00f), 4)
def d11 : Data := ⟨![[(2, 7), (4, 6), (5, 2), (6, 5), (7, 8)], [(1, 6), (3, 2), (4, 0), (7, 1), (8, 8)], [(4, 7), (5, 1), (6, 8), (7, 5), (8, 3)], [(0, 0), (1, 1), (6, 7), (7, 3), (8, 5)]], ![[[36], [68], [17, 36]], [[10], [24], [24, 129]], [], []]⟩
def k11 : Cache := ![(recBits% 11 0x68c517a2d45684d08a0d41555aaa552aa14428750a5b0b51692d0560ab14e296528a494728c5147a0f31e02dc5a8ae1562a8548a814c1ec3d0780bc1742e05a0b215c2a84007c0f41b0350680cc190310600bc1702d0440841001f03a0700d81a0240440800f),(recBits% 11 0x345e8ad14a1141e82aac554aa144a8750c5b0b596a2d0560ab9562aa538a694c292520a394628a3d0798f11e02dc5b0b51682b8568ac1562a4540a714c2943d8780bc1742d8590b01582a84007e0f81e03606a0c41782d0440841001f03a0700d81a03204808810),(recBits% 11 0x68bd16a2b45284507a0d415562aa552aa144a8750ca14b59692d0560ab9552a8538a694b294524a414628a3d0798f21702dc5a0ae1582a8548a814e1f03d8790ba1702d8590ae1582003e07a0f01b0350680cc190310600bc168220420800f81e03806c0d0190260480800f),(recBits% 11 0xd17a2d45684507a0cab1552a9550a2543a862d85a4b41582ae554aa14e29a528a494828c3d0798f21e23c05c0b716c2d45a0ad1582a8548a814c1f03d87a0f21e02f05c0b41602b85607e0f81e83c06c0d41a0310600bc110210400780e81b03404c09011)]
theorem table11 : correct roots z11.1 d11 k11 = true := by decide +kernel
theorem single11 : fast roots z11.1 z11.2 d11 k11 1 = true := by decide +kernel
def q11 := quick z11.1 z11.2 d11 k11 2
theorem step11_0 : (pairRows.take 40).all q11 = true := by decide +kernel
theorem step11_1 : ((pairRows.drop 40).take 40).all q11 = true := by decide +kernel
theorem step11_2 : ((pairRows.drop 40).drop 40).all q11 = true := by decide +kernel
theorem double11 : fast roots z11.1 z11.2 d11 k11 2 = true := by
  change pairRows.all q11 = true
  apply joinRows 40 step11_0
  apply joinRows 40 step11_1
  exact step11_2

theorem tray11 : OddFour.Cells.check roots z11.1 z11.2 d11 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table11 single11 double11
theorem pass11 : certifyFull roots z11.1 z11.2 d11 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray11,by decide +kernel⟩
theorem ready11 : readyFull (base roots) (OddTwo.Small.colour z11.1) z11.2 := wordFull lab tri pass11
def batch : Palette := [z8, z9, z10, z11]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready8
  · exact ready9
  · exact ready10
  · exact ready11
end EFL13M33Three.QuadNine.OddFive.Cells.Y11.B8


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y11.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [148, 224, 296, 336, 386]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z12 : ℕ × Shade := ((recBits% 11 0x1c1150aa0ca294328209405702e012925044681902a0424244c8510921041861091116124238320620a81402402a0500700d), 2)
def d12 : Data := ⟨![[(1, 3), (4, 1), (5, 6), (6, 5), (7, 0)], [(0, 5), (4, 3), (5, 1), (7, 4), (8, 8)], [(3, 3), (4, 7), (5, 5), (6, 1), (8, 0)], [(1, 4), (2, 7), (6, 0), (7, 6), (8, 5)]], ![[], [[17], [48]], [[24]], [[6], [66], [260]]]⟩
def k12 : Cache := ![(recBits% 11 0xd18a2f45a8ad14a1342283d06a0aaad552a9550a2143a8650a5b0b51692d0560ab1552a8538a614b29251ca31451e83cc780b816e2d45a0ae15a2ac540a614a1ec3d0780bc1742e0590b015c2a84007e0f41e0360680cc1883005e0b41082003e0740e01b03404c09010),(recBits% 11 0x345a8ad14a1141e832aa552aa144a8750c5b0b596a2d25a0ab9562aa550a714d29852ca514928e5187a0f01702dc5a8b415a2ac550a91502983e07b0f41e02f05d0b81682c0570800fc1f03d0780d81a8340660c41802e0440841001f03c0740e01b02604808810),(recBits% 11 0xd17a2d4568a508a0f41a82aac556aa954a89510a1d4296c2d45a4ac1562aa550a714c294524a394628a3d0798f01702dc5a8b415c2b4558aa1502985287b0f41782e85c0b41642c0570aa1001f83e07a0d81a8330620bc1702104007c0f01d03806c0d0130240440800f),(recBits% 11 0x68bd16a1141e83505558aa954aa8512a1d4296c2d65a4b41582ae550a714d292520a30f41e63c8788b816e2d85a0ae15a2b0558a91502985287c0f61e43c05e0ba1702d8590b015c2b0550800f81e0350680cc1883005e0b8168220420740e01b03204c08810)]
theorem table12 : correct roots z12.1 d12 k12 = true := by decide +kernel
theorem single12 : fast roots z12.1 z12.2 d12 k12 1 = true := by decide +kernel
def q12 := quick z12.1 z12.2 d12 k12 2
theorem step12_0 : (pairRows.take 40).all q12 = true := by decide +kernel
theorem step12_1 : ((pairRows.drop 40).take 40).all q12 = true := by decide +kernel
theorem step12_2 : ((pairRows.drop 40).drop 40).all q12 = true := by decide +kernel
theorem double12 : fast roots z12.1 z12.2 d12 k12 2 = true := by
  change pairRows.all q12 = true
  apply joinRows 40 step12_0
  apply joinRows 40 step12_1
  exact step12_2

theorem tray12 : OddFour.Cells.check roots z12.1 z12.2 d12 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table12 single12 double12
theorem pass12 : certifyFull roots z12.1 z12.2 d12 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray12,by decide +kernel⟩
theorem ready12 : readyFull (base roots) (OddTwo.Small.colour z12.1) z12.2 := wordFull lab tri pass12
def z13 : ℕ × Shade := ((recBits% 11 0x705609a8328208c1080d011c0b804a4941112052444848990a2104106108a1122204386308c114220320620c0148280320580a80e), 2)
def d13 : Data := ⟨![[(1, 1), (2, 4), (4, 6), (6, 7), (7, 0)], [(0, 3), (1, 8), (2, 1), (7, 7), (8, 0)], [(4, 3), (5, 6), (6, 4), (7, 1), (8, 8)], [(3, 5), (4, 1), (6, 0), (7, 8), (8, 7)]], ![[[18], [12, 18], [18, 68]], [[260], [34, 260]], [[48]], [[24]]]⟩
def k13 : Cache := ![(recBits% 11 0x34628bd16a2942684507a0d41555aaa550a2143a8650a5b0b49682b0558aa14e29852ca494728c3d0798f016e2d85a0ae1582ac548a814e2985287c0f61e43c05d0b61642b0550800f81e03606a0d01983005e0b8168220420800e81c03204c09011),(recBits% 11 0xd17a2b42283d06558aa954aa8512a1d4316c2d65a8b49682b055caa14e29a530a51492905187a0f31e43c4780b716a2d0570ac1542a4540a70f81ec3d0780ba1702d0590ae1582003d0780d81a8340600bc170220420780e81c03404c09011),(recBits% 11 0x68bd16a2b42283d06a0aab154aa8512a1d432852d85acb41572aa550a714d296528a494628a3d0798b816e2d85a0ae15a2b0550a814e2943d87a0f21782e85c0b61642c0570ac1001f83e07a0f01b0350680cc1883005e0b8168220420800f81e03a0700d8190260480800f),(recBits% 11 0x345e8b515a2942283d06558aa954a8950ea194296c2d65a4ac1552a8538a694b292520a28f41e63c8780b816e2d45a0ad1582ac550a914e2985287c0f41782e85a0b015c2a83f07c0f41b0350680cc1883005c0881082003e0780e81c0360680c8130240440800f)]
theorem table13 : correct roots z13.1 d13 k13 = true := by decide +kernel
theorem single13 : fast roots z13.1 z13.2 d13 k13 1 = true := by decide +kernel
def q13 := quick z13.1 z13.2 d13 k13 2
theorem step13_0 : (pairRows.take 40).all q13 = true := by decide +kernel
theorem step13_1 : ((pairRows.drop 40).take 40).all q13 = true := by decide +kernel
theorem step13_2 : ((pairRows.drop 40).drop 40).all q13 = true := by decide +kernel
theorem double13 : fast roots z13.1 z13.2 d13 k13 2 = true := by
  change pairRows.all q13 = true
  apply joinRows 40 step13_0
  apply joinRows 40 step13_1
  exact step13_2

theorem tray13 : OddFour.Cells.check roots z13.1 z13.2 d13 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table13 single13 double13
theorem pass13 : certifyFull roots z13.1 z13.2 d13 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray13,by decide +kernel⟩
theorem ready13 : readyFull (base roots) (OddTwo.Small.colour z13.1) z13.2 := wordFull lab tri pass13
def z14 : ℕ × Shade := ((recBits% 11 0x704e08a8728a08406808e09c0a5144488102120224440851051843046008b10a2103086008c114190310600a40d01902e0380680c), 3)
def d14 : Data := ⟨![[(1, 1), (4, 5), (5, 2), (7, 0), (8, 6)], [(3, 6), (5, 5), (6, 7), (7, 4), (8, 0)], [(0, 4), (5, 1), (6, 0), (7, 7), (8, 2)], [(1, 5), (2, 4), (4, 1), (7, 8), (8, 7)]], ![[[18]], [[136]], [[65], [129], [48, 65]], [[260], [34, 260], [136, 260]]]⟩
def k14 : Cache := ![(recBits% 11 0x68bd16a2b42283d05558aa95428950ea18b616b2d45a4ac1572ac550a714d29852ca494828c5147a0f31e02e05a8b415c2b4558a91502985287c0f61e83c05e0b81602b8550800fc1f03d0780d81a8330620bc1702d0420800f81d03806c0d01902604808810),(recBits% 11 0x345e8b515a2942283d05558aa944a8750ca14b616b2d2560ab95429c52ca5149290518a28f41e63c05b8b61682b8568ac1542a4540a714a1f03d87a0f21742e05b0b41642c0570ac1001f83d06c0d41a0330600bc170220420800f81d03806c0d0190260480800f),(recBits% 11 0xd17a2d45284507a0cab1552a9550a254396c2d65a0ac1572aa550a714d296520a30f41e43c05c0b71682b8568ac1542a4540a70f81ec3d0790f01782e85b0b41642c0570ac1001f03d0780d41a0330640c41802e0440841001f03c0740e01b03404c08810),(recBits% 11 0xd17a2942283d06558aa954a8950ca14b616b2d25a0ac1572ac538a694c292520a394628a3cc788f01702dc5b0b415c2b0558a915029c530a50f81ec3c8780bc1742d8590b01582a83f07c0f01b0350680cc1883005e0b8168220420800e81b03204808810)]
theorem table14 : correct roots z14.1 d14 k14 = true := by decide +kernel
theorem single14 : fast roots z14.1 z14.2 d14 k14 1 = true := by decide +kernel
def q14 := quick z14.1 z14.2 d14 k14 2
theorem step14_0 : (pairRows.take 40).all q14 = true := by decide +kernel
theorem step14_1 : ((pairRows.drop 40).take 40).all q14 = true := by decide +kernel
theorem step14_2 : ((pairRows.drop 40).drop 40).all q14 = true := by decide +kernel
theorem double14 : fast roots z14.1 z14.2 d14 k14 2 = true := by
  change pairRows.all q14 = true
  apply joinRows 40 step14_0
  apply joinRows 40 step14_1
  exact step14_2

theorem tray14 : OddFour.Cells.check roots z14.1 z14.2 d14 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table14 single14 double14
theorem pass14 : certifyFull roots z14.1 z14.2 d14 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray14,by decide +kernel⟩
theorem ready14 : readyFull (base roots) (OddTwo.Small.colour z14.1) z14.2 := wordFull lab tri pass14
def z15 : ℕ × Shade := ((recBits% 11 0x1c15822a0d409452865041280d015c13814a68851020424042c830c1124240438620900c81882904c0900c81802a0380680c), 3)
def d15 : Data := ⟨![[(2, 7), (3, 0), (5, 4), (7, 2), (8, 1)], [(1, 6), (3, 8), (4, 5), (7, 7), (8, 2)], [(2, 1), (4, 6), (6, 2), (7, 0), (8, 8)], [(4, 7), (5, 1), (6, 5), (7, 4), (8, 0)]], ![[[260], [10, 260]], [[10]], [[68], [68, 257]], []]⟩
def k15 : Cache := ![(recBits% 11 0x1a2f45684507a0d415562aa550a1d432852d65a8b41582ae558a714d29852ca5149290518a28f41e23c05c0b716a2b8568aa1522a0530a50f81ec3c05d0b816c2d0590b015c2a84007e0f81b0340640c41802f05a0881082003e0740d81a02604808810),(recBits% 11 0x345e8b515a2942283d06558aa95428950ea194296c2d65a8b41582ae558aa95429c534a614929051ca31451e63c4780b816e2d45a0ae15a2b0558a915029c5287c0f61e02f05d0b61642c0560aa1001f83e06a0d01883005a0881082003e0700d81a03204c08810),(recBits% 11 0x68bd16a2b42283d05558aa954aa8512a1d4316c2d65a4ac15529a52ca5149290518a28f41e63c05c0b716c2d4570ac1562a8540a714c2943e07b0f41e02f05d0b81642b8550800fc1f03606a0cc190310600bc1702d0440841001f03a0700d0130240440800f),(recBits% 11 0xd16a2b45284507a0d415562aa552aa144a8750a5b0b59682ae554aa14e29a52ca514928c5147a0f31e42e05b8b415a2b0550a915029c5287c0f41e42f05d0b81602b8560800fc1f03d0780d81a8340660c81883005c0b41102104007c0f01d03806c0d01902604808810)]
theorem table15 : correct roots z15.1 d15 k15 = true := by decide +kernel
theorem single15 : fast roots z15.1 z15.2 d15 k15 1 = true := by decide +kernel
def q15 := quick z15.1 z15.2 d15 k15 2
theorem step15_0 : (pairRows.take 40).all q15 = true := by decide +kernel
theorem step15_1 : ((pairRows.drop 40).take 40).all q15 = true := by decide +kernel
theorem step15_2 : ((pairRows.drop 40).drop 40).all q15 = true := by decide +kernel
theorem double15 : fast roots z15.1 z15.2 d15 k15 2 = true := by
  change pairRows.all q15 = true
  apply joinRows 40 step15_0
  apply joinRows 40 step15_1
  exact step15_2

theorem tray15 : OddFour.Cells.check roots z15.1 z15.2 d15 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table15 single15 double15
theorem pass15 : certifyFull roots z15.1 z15.2 d15 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray15,by decide +kernel⟩
theorem ready15 : readyFull (base roots) (OddTwo.Small.colour z15.1) z15.2 := wordFull lab tri pass15
def batch : Palette := [z12, z13, z14, z15]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready12
  · exact ready13
  · exact ready14
  · exact ready15
end EFL13M33Three.QuadNine.OddFive.Cells.Y11.B12
