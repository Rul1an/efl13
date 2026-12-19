module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y12.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [152, 224, 296, 336, 388]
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

def z0 : ℕ × Shade := ((recBits% 11 0x6a14a294328205c05808e05c02624c082904a0840a4889091120e30c4808a10c21029051092110188300500680c01602a0500700d), 0)
def d0 : Data := ⟨![[(0, 4), (3, 2), (4, 7), (7, 8), (8, 5)], [(1, 3), (2, 8), (5, 6), (7, 4), (8, 2)], [(3, 8), (4, 3), (6, 7), (7, 6), (8, 1)], [(3, 4), (5, 2), (6, 5), (7, 1), (8, 6)]], ![[[129]], [[34], [258], [34, 68]], [[72], [17, 72], [72, 257]], [[72], [36, 72], [72, 129]]]⟩
def k0 : Cache := ![(recBits% 11 0x68650ba1542283d0651ca2d4528950e5b0b596a2d0560ab9562a8538a694c296528a494728c3d0788f01702dc5b0b51682b8568ac1562a0538a60d019c328640bc1742d0590b01582003f07c0f01b0350680c81883005e0841001f03c0740e01a02604808810),(recBits% 11 0x343686508a0f4194728c516a1d432852d85acb49682ae558aa14e29a530a594929051ca28f41e63c05c0b71682b8558a9150298528680ce1902e85c0b61642c0570ac1542003f07c0d81a8340660c41802f05c0b4110210400740e01b03204c09010),(recBits% 11 0x1a1b43285d08a0f4154728b514a2543a8650a5b0b49582ae554aa14e29a52ca51492905187a0f31e42dc5b0b51682b8568ac1562a8548a814e298528680cc1902f05d0b81682c0570aa1001f83e06a0d0198310600bc170220420800f81e03a0700d0190260440800f),(recBits% 11 0xd0da1942e85508a0f41a82a8e518a2d4528950ea14b59692b055caa14e29a52ca5149290518a28f41e63c8780b816c2d0570ad1582a4540a50ce198328640bc1742e05a0b215c2b0550800fc1f03d06c0d0198310600bc1702204207c0f01d03806c0d0190240440800f)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x384b08d41a8102202b804c28290420640a81091121212418610c118024c45085108148258460880c81802a0520a0138190300500700d), 1)
def d1 : Data := ⟨![[(2, 7), (3, 3), (6, 5), (7, 8), (8, 4)], [(3, 4), (4, 6), (6, 7), (7, 0), (8, 8)], [(2, 2), (4, 0), (5, 6), (7, 4), (8, 5)], [(0, 0), (5, 5), (6, 8), (7, 3), (8, 7)]], ![[[12]], [[72]], [[20]], [[33], [129], [36, 129]]]⟩
def k1 : Cache := ![(recBits% 11 0xd0da1942e85508a0f41a82a8e516a2944a8750c5b0b59682b055caa94e29a52ca514828c5147a0f31e43c45c0b616a2b4560ab1542a4540a714a19c330650bc1702d85a0b21602b0550800fc1b0350680c41782d0440841001d03806c0d0130240440800f),(recBits% 11 0xd0da1942e85508a0f41a82a8e518a2d4528950ca14b616b2b0554aa14e29a52ca51492905187a0f31e02dc5b0b51682b8568ac1562a4540a714c294340670cc1742e05a0b21602b8550800fc1f03d06c0d41983005e0b81102104007c0f01d03806c0d0190260480880f),(recBits% 11 0x1a1b43285d0aa1141e8328c516a2944a8750ca14b616b2d25a0ac1572ac538a694c296524a394628a3d0798f01702dc5a8ae1562a8548a814c294340660bc1742e05a0b015c2a83f07c0f41b0350680cc190310600bc1702d0440841001f03a0700d81a0260480800f),(recBits% 11 0xd0da1942e85508a0f4194728c514a1d4316c2d65a4b41582ae554a714d296528a494828c3cc790f01702dc5a0ae15a2b0550a914e1a0338660ca1902f05d0b61682c8580ae1001f83e0780d41a0330640c41802e0440800f81e03a0700d81a02604808810)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x709610a8328203405704e0531a0840a48888910214420820921122204308510814828850094114220320620a81482804c0900c80f), 1)
def d2 : Data := ⟨![[(1, 6), (3, 0), (5, 2), (7, 3), (8, 8)], [(2, 8), (4, 6), (6, 7), (7, 0), (8, 4)], [(0, 4), (3, 2), (4, 5), (5, 8), (8, 3)], [(3, 3), (5, 5), (6, 0), (7, 4), (8, 7)]], ![[[34], [258], [129, 258]], [[20], [20, 258]], [[9], [17], [9, 34]], [[72], [33, 72]]]⟩
def k2 : Cache := ![(recBits% 11 0x686d0ca1141e8328e518a2d44a8650a5b0b596a2d0560ab1552a8538a694c296524a414728c5147a0f31e02e05b8b51682b8558a9150298528680ce198328640bc1742e05b0b215c2b0550800fc1f03606a0d01883005e0b41102103e0740e01b03204808810),(recBits% 11 0x343285d0aa1141e82a8e518a2d4528950ea194296b2d25a0ac1572aa538a694b294524a414628a3d0790f016e2d85a8ae15a2b0558aa1522a0530a50d019c2e85c0b41642c0570aa1001f83e06c0d4198320620c01782e05a0881082003e0740d81a02604808810),(recBits% 11 0x1a1b43285d0aa1141e8328e51aa3145a8a512a214396c2d65a8ab9562aa550a714d296528a494828e5187a0f11e02e05b0b51582ac550a914e298340670ca1902f05d0b61602b04007e0f81e03606a0d0190310600881082003c0740e01b03404c08810),(recBits% 11 0x343685d0aa1141e8350551ca3145a8a512a1d432852d85a4ac1572aa538a694a292520a31451e83cc780b816c2d0570ad1582a0538a50ce198328640bc1702d85a0b21602b8560800fc1f03d06a0d0198310600bc1102104007c0f01d0380680c8130240440800f)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x709542a8350205c05808e0d30a0a41281902a042444448810418230049091110218420520a01281802a0500981281a0320600b80d), 0)
def d3 : Data := ⟨![[(2, 2), (4, 8), (5, 7), (6, 6), (7, 3)], [(3, 3), (4, 6), (5, 4), (6, 2), (8, 1)], [(0, 4), (3, 8), (5, 2), (7, 1), (8, 6)], [(1, 3), (3, 7), (4, 1), (7, 5), (8, 2)]], ![[[36], [48], [68]], [[48], [72], [48, 65]], [[9], [9, 34]], [[10]]]⟩
def k3 : Cache := ![(recBits% 11 0x68750da1942a84507a0d4154628b514a21432852d85a8b49682ac554a714c296528a494728c514798f01702d4570ad1562a8548a814c294340670cc1782e85c0b41642c0570aa1001f83e07a0d81a8340660c81882f05c0b41102103e0740e01b02604808810),(recBits% 11 0x34368650ba1542283d0651ca354628a512a2143a8650a5b0b49582ac554a714c296528a394628a3d0798b816e2d0568ab1542a4540a614a1a0338660c81782e85a0b21602b85507e0f81e83606a0d0198310600bc1102104007c0f01d03806c0d0190260440800f),(recBits% 11 0x686d0ca1542283d06518a2d4528950ea18b616b2d4560ab9562aa550a714d29852ca514928e5187a0f31e23c05b8b51682b8558aa1522a0530680ce198328640bc1742e05b0b21602b8560800f81e03606a0d01903005e0881082003e0780e81c03604c09010),(recBits% 11 0xd0da1942e84507a0ca394628b512a1d4296c2d65a8b41582ae558aa94e29a530a5949290518a28f41e63c45c0b716c2d45a0ae15a2ac548a714c294340650c81782e85b0b21602b0550800fc1e0360680c41802f05a0881082003a0700d81a03204808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y12.B0
