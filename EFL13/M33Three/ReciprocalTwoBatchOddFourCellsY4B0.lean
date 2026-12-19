module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y4.B0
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

def z0 : ℕ × Shade := ((recBits% 11 0x720582b030861041181502604406808a8950aa04248410520540858c8910820a30845088108144280490600980d01902c0540a00f), 1)
def d0_0 : Data := ⟨![[(7, 2), (8, 8), (3, 6), (4, 5), (5, 3)], [(4, 7), (7, 8), (8, 4), (6, 3), (5, 2)], [(3, 5), (4, 6), (6, 7), (8, 0), (2, 8)], [(5, 8), (3, 2), (7, 6), (6, 5), (1, 3)]], ![[[264], [18, 264], [132, 264]], [[48], [48, 129], [48, 192]], [], [[34]]]⟩
def k0_0 : Cache := ![(recBits% 11 0xd2ba514628bd16a1d4368650aa1341e82bc4786f09e0a9852ca554728d518a2d4428750c560ab9562aa550a714d29852ca514929051ca30f21e23c05b8b616a2d0560ab1542a0538a614a198328640bc1702d8590ae1582a84007e0f41e03606a0cc190310600b81682204207c0f01d03806c0d0190260480880f),(recBits% 11 0x34b294d28a2f4568a50ea1b42e84d08a0d415e23c2780a614ba96528a3946a8a512a1d429582aa550a714c296528a394628a3cc788b716c2d45a0ad1582ac550a814e298528680cc1942e85c0b61642c0570ac1001f83e07a0f01b0350680cc190310600b8168220420800f81e03a0700d81a0260480880f),(recBits% 11 0xd2ca554a68b515a2943a85d0aa1341e833c4782f014ba9652aa3946a8c516a2944a8850ea19429572aa550a714d296528a494828c5147a0f31e43c05b0b51682b8568ac1562a4540a714c294338660c81782e85c0b41642b85507e0f81e8360680cc1883005e0b81082003c0700d0190240440800f),(recBits% 11 0xd2ba554a28c517a2d45286d0ca1742a84d07a0d415e23c1780a614aa9451aa2d4528850ca14ac1562aa550a614b294524a39451e83cc790f11702dc5b0b51582ac548a814e298338660ca1902e85c0b41642c0570ac1542003f07c0f01a8340640c41802f05a0840f81e03a0700d81a03204808810)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x1c8760ac0d8084304a0540880b01150212422825042062c45808990820c414608c011421c2884a0920c41802604a0900d0190300580a00d), 0)
def d1_0 : Data := ⟨![[(3, 6), (2, 1), (4, 7), (7, 2), (5, 5)], [(6, 4), (7, 7), (8, 1), (1, 8), (5, 6)], [(3, 4), (6, 2), (8, 6), (7, 5), (4, 1)], [(5, 2), (6, 3), (3, 8), (0, 1), (4, 4)]], ![[[20], [132], [48, 132]], [[34], [66], [66, 132]], [[264]], [[33], [48], [9, 48]]]⟩
def k1_0 : Cache := ![(recBits% 11 0xd2ca554a68c517a2d45286d0ca1742a84d08a0f41a82bc4784f05e029852ca394628b514a2543a8650a560ab9562a8538a694c294524a414728c3cc788f016e2d85a0ad1582ac550a814e298528680c81782e85b0b21602b0550800fc1f03606a0d0198310600b81102103c0700d8190260440800f),(recBits% 11 0xd2ca574a694518a2f4568750ba1542684506a0af11e1bc252ea594a28e518a2944a8850e560ab15529c52ca414728c3cc790f11e02dc5b0b51682b0558a714c294340670cc1943205c0b61682c8580ae1582a84007e0f81e83c06c0d0198320620c01782d0440800f01d03806c0d0190260440800f),(recBits% 11 0x1a594ae8c517a2b43a85d0aa1342283505788f09e029852aa514728c516a2944a8750c560ab9562a8534a614a292520a28f31e43c4780b816e2d85a8b415c2b4560ab1522a0538a614a19c330640ba16c2d0580ae1582a84007e0f81e83606a0d0198310600bc170220420800f81e03a06c0d0190260480880f),(recBits% 11 0x34b295d29a2f45a8ad14a1d4368650ba1542683d05788f0de13c0530a5d4b295528a3946a8c514a1d432852b055caa14e298528a494728a3cc790b816e2d85a8ad1582ac548a60ce1983285d0b816c2d0570ac1542003f0780d81a8330640c41702d0440841001f03c0740d81a03204c08810)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x1c859072058284508608c0b80b01180aa342484104a0840c8148990a212418820c218024448089108148240470600a81402502c0540a00e), 8)
def d2_0 : Data := ⟨![[(5, 0), (4, 2), (6, 3), (8, 1), (3, 4)], [(4, 6), (0, 0), (3, 3), (6, 7), (7, 1)], [(8, 5), (3, 7), (5, 6), (7, 0), (4, 3)], [(7, 4), (8, 0), (6, 1), (2, 6), (1, 7)]], ![[], [[129]], [[48], [264], [130, 264]], [[6], [66], [6, 192]]]⟩
def k2_0 : Cache := ![(recBits% 11 0x34aa94d28a3145a8a50ea1942e85509a0d415e23c3780a614ba9652aa514728d516a2944a8850ea19429582ae554aa14e29a52ca5149290518a28f41e63c85c0b716a2b8568ac15229c530670cc1902f05c0b41642c0570aa0f81e83c06a0d0198320600bc168220420800f81d03806c0d0190240440800f),(recBits% 11 0xd2ca574a68c517a2d4568a50ea1b43285d0aa1342282bc2782f014ba9652aa5146a8b514a21439582ac554aa14e29852ca494728a3d0798f21e22e05b8b51682b8568ac1562a8540a714a1a0338660ca1742e05b0b21602b83f07a0f01b0350660c81883005a0881082003c0740d8190260480880f),(recBits% 11 0x1a594ae8c517a2d4568750da1942e84507a0cf11e13c1780a614b295518a2d4528950ca14ac1572ac554aa14e29a52ca514929051ca30f31e22dc5a8b415c2b4558aa1522a0530a50ce198328640ba1702d85a0b015c2b0550800fc1f03c06c0d41a0310600bc1682204007c0f01d03806c0c8130240440800f),(recBits% 11 0x69652aa514628b514a1b43285509a1141e82bc4786f054c29652aa354628b512a1d431582aa550a594a292520a31451e83cc790f11e02e05b0b51682b4560ab1542a4540a614a1a0330650ba16c2d0590b015c2b0550800f41e0350680cc190310600bc1702d0400780d81a03204808810)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x720e40b056021142184104e05409808c0980aa2424845082072c6440848c0112220430851081482884a092120228310500981281a02a0500700c), 1)
def d3_0 : Data := ⟨![[(3, 0), (5, 8), (8, 4), (6, 3), (7, 5)], [(4, 5), (1, 8), (6, 4), (3, 3), (8, 2)], [(7, 2), (4, 0), (3, 5), (5, 6), (0, 4)], [(5, 2), (2, 5), (6, 7), (4, 4), (8, 0)]], ![[], [[66]], [[9], [17], [9, 130]], [[36], [18, 36]]]⟩
def k3_0 : Cache := ![(recBits% 11 0x34b295d29a3145e8a50ea1b42e85509a1141a82bc2782f014ba9652aa5146a8c516a2143a852b0558aa95429c530a594a29251ca30f41e63c8780b816e2d8570ac1542a4540a714a1a0338660ca1902f05d0b816c2d0590b015c2b0550800fc1f03d06c0d41a0330620c01782e0440840f81e03a06c0d0190240440800f),(recBits% 11 0x34aa94d28a2f45a8a50da1942a84507a0d415e23c3782f014c29752ca554a28e51aa3145289510a1d429582ae554aa14d294524a414628a3d0798f21e22e05b8b616a2d0570ac1542a4540a714c294340670cc1942f05d0b81602b85607c0f41e0360680c81882f05c0b41102103c0740d81a03204c09011),(recBits% 11 0x1a594ae94d28a3145e8b515a2943a8650ba1542283d06a0af11e13c1530a5d4b29551ca354628850ea18ac1572ac554aa14e29a530a594828e5147a0f21e02e05b0b415c2b0558aa14e298528680cc1902f05d0b81682c0570800fc1e83606a0cc1902e05a0841001f03c0700d81a0320480800f),(recBits% 11 0x1a574a694517a2d45286d0ca1742a84507a0d415e23c3782f014c297528a354628b514a254428750ca14ac1572a8538a694b290518a28f41e43c45b8b615c2b4560ab1522a0530680cc1902f05b0b41642b8560800fc1f03606a0d0198320620c01782e05a0881001e03a0700d8190260480880f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y4.B0
