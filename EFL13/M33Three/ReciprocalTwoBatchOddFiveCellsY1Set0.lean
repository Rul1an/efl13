module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y1.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [11, 56, 196, 336, 416]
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

def z0 : ℕ × Shade := ((recBits% 11 0xe82d0150210c1282304204c0880ec452124144682102a043064849010a21241848890114218428520921182203005c0b41601b), 3)
def d0 : Data := ⟨![[(0, 2), (3, 5), (5, 1), (6, 7), (7, 0)], [(1, 0), (2, 5), (3, 6), (5, 2), (7, 7)], [(0, 1), (2, 6), (6, 5), (7, 4), (8, 0)], [(1, 5), (3, 4), (4, 8), (6, 0), (8, 6)]], ![[], [], [[5], [65], [65, 260]], [[66], [20, 66], [66, 136]]]⟩
def k0 : Cache := ![(recBits% 11 0x1a594ae95518a2d4568a50ea1b43285d0aa1342283d065a6b4968ad0556aa95428d516a294428750c790f09e02d85a8b414e29852ca514928e5185c0b716a2d0570ad1562a8548a814c1a0338660ca1902f05d0b816c2c8580ae1001f83c0440841001f03c0700d81a),(recBits% 11 0xd2ca534a28bd16a2943a86d0ca1742684507a0d41569ad15a0aad54aa851aa3145a8850ea19429e43c4784f016c2d65a4b414e29a52ca494828e518a28b816c2d0570ac1562a4530a50d019c330640bc1702d8590b015c2a84007e0f0110210400740e01b),(recBits% 11 0x34ae95529a5145e8b514a1b43285d0aa1141e832d45a4b41562aa552aa14728c516a2543a863c878cf09e02d85acb496829c534a514928c2e05b8b61682b8560ab1542a4540a70d01983205e0ba1702d85a0b21602b04007e0f8110210400780e01b),(recBits% 11 0x34ae95528a2f45a8ad14a1b43285d08a0d41569ad15a0ab155aa851ca354628b512a2143a8650a790f09e02d85a8b414c296524a39451702dc5b0b51682b8568ac15029c530a50d019c3205e0ba16c2c8580ac1001f83e0780881081f03a06c0d019)]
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
def z1 : ℕ × Shade := ((recBits% 11 0xe81d0150aa04228430460540680b01189311446829042043004888510921041c710e11c024c430510a012c2304505a0600b014), 0)
def d1 : Data := ⟨![[(3, 1), (4, 2), (5, 6), (6, 3), (7, 7)], [(0, 3), (1, 6), (2, 7), (5, 2), (7, 4)], [(2, 4), (3, 5), (4, 1), (6, 2), (8, 8)], [(3, 3), (4, 4), (5, 5), (7, 2), (8, 1)]], ![[[96]], [[33], [6, 33], [33, 66]], [[72], [260], [18, 72]], []]⟩
def k1 : Cache := ![(recBits% 11 0x1a594ae94d18a2f45a8a50ea1b43285d0aa1141e835055a6b49682ab554aa546a8c516a294428750c790f096c2d45a4a614b294524a394628a2e05b8b51682b8568ab1542a4540a614a1a0330640bc1742e05a0b21602a84007e0f81e8220420800f81d03806c0d019),(recBits% 11 0x69652ba554a28c515a294368650aa13422832d35a4b45682ab554aa55428d518a294428750c790f11e13c05acb51692d0538a694a292520a39461702d45a0ae1582a8538a60d019c3285e0ba1702d0590b015c2003f07a0f01102103c0740e01a),(recBits% 11 0x695d2aa5145a8ad0da1942e84507a0d4156a2d35a2b4155aaa550a3946a8c514a254428650a790f09e02d85a8a714c296528a394628a2dc5b0b515c2b4560ab1542a4540a714c1a0338650ba16c2d0590b01582a84007e0f81102103e0740e01b),(recBits% 11 0x34ae95529a2d4568a50da1942a84507a0d4156a2d25a0ab1552a951ca2d4528750ca14f19e13c05b0b596a29c534a614b294524a414728c5145c0b716a2d0570ad1562a8548a814a1a0338660bc1742e05a0b21602b8550800fc1f03d0420800f81e03a0700d019)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x741d42a835021041181502602c046248850520840c8150218230248490109208388700891102182804a08c114190310340640c017), 4)
def d2 : Data := ⟨![[(0, 2), (1, 1), (3, 7), (4, 8), (8, 5)], [(0, 5), (4, 2), (5, 7), (6, 0), (7, 3)], [(2, 5), (4, 3), (5, 2), (6, 8), (7, 6)], [(2, 3), (3, 8), (6, 5), (7, 1), (8, 0)]], ![[[264], [5, 264], [17, 264]], [[129], [144], [66, 129]], [[96], [20, 96]], [[72], [264], [72, 144]]]⟩
def k2 : Cache := ![(recBits% 11 0x34ae94517a2d45686d0ca1542283d065a8b4968ad0558aad54a8d518a2944a8850c790f19e23c2780b616b2d25a0a714d298524a41471702dc5b0b51682b8568ac1542a4540a714c1a0330640bc1702d0590ae1582003f07a0f01102103c0740d81a),(recBits% 11 0x1a594ae95529a514628bd16a2943a86d0ca1742a84507a0cb49682ab554aa146a8c516a21431e43c2780b51692d0538a614a29251ca30b816a2d0568ab1542a4540a60d019c330640bc1742e05a0b21602b84007e0f81e83c0440840f81e03a0700d81a),(recBits% 11 0x34b295d2aa534a28c517a2b4368650ba1542684507a0ab4d692d0556aa55428d518a2d4428750ca14f09e02d85a8b414e296528a494728c5145c0b716a2b8568aa1522a0530a50d019c3305e0ba1702d0580ae1541f83e07a0881082003e0740d81a),(recBits% 11 0xd2aa5145e8b515a1b43285d0aa1141e832d25a2b41562aa550a3945a8a512a1d432853c878cf09e02d85aca714d296528a494628a2dc5b0b515c2b4560ab1522a0538a614a1a0330650bc1742e05b0b41642c0570ac1542003f07c0881082003e0740e01b)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x1d0308a10c1081501d893114829011122040c60090920212418829041c62484808a11221442052094124240460880c8188300580640c015), 5)
def d3 : Data := ⟨![[(0, 6), (1, 8), (3, 0), (4, 1), (5, 7)], [(3, 4), (4, 6), (5, 0), (6, 8), (7, 7)], [(2, 0), (3, 2), (5, 4), (7, 8), (8, 7)], [(0, 0), (4, 2), (6, 4), (7, 1), (8, 3)]], ![[[18], [34], [18, 264]], [], [[12], [12, 129]], [[129], [144], [65, 144]]]⟩
def k3 : Cache := ![(recBits% 11 0x1a594ae94d18a2d4568a50ea1b43285509a1141d6a2d25a2b41562ab552aa14728d514a254428750c788f09e02d85acb496829c534a614a29051ca30b716c2d45a0ad1582a0538a60d0198328640b81682c8570ac0fc1e83c0440841001e03a0700d81a),(recBits% 11 0x34b295d2aa3145e8b515a2943a86d0ca1742683d06a0ab4d692d0556aa954a8d516a294428750c790f09e02d85a8b494e29852ca514728c5145c0b716a2d0570ad1542a4540a614a1a0338660ba1702d0590b015c2a83f07c0f41102104007c0f01d03806c0d019),(recBits% 11 0xd2ba554a28bd16a2b43685d0aa0f41a82ad45a4b45682ac554aa14728c516a25432853c878cf09e02d85acb516829c534a614a29051ca31451702dc5a8ae15a2ac550a9150298528680ce1942e85c0b61682c8580ae1582a83f07c0881082003e0740e01b),(recBits% 11 0x34ae95529a5145a8ad14a1b42e85508a0f419692d0558aa954aa851ca3145a8950c790f09e02d65a4b414e29a528a494828c2e05b8b616a2d0570ad1582ac550a814e298340670c81782e85c0b41642c0570800fc1f03d0780841001f03c0740e01b)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y1.B0


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y1.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [11, 56, 196, 336, 416]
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

def z4 : ℕ × Shade := ((recBits% 11 0x741681a8708609410811019892404448851020940a810c0122242418829041c238049091120228250490901141982e0580680c814), 0)
def d4 : Data := ⟨![[(0, 8), (3, 1), (4, 5), (6, 3), (8, 7)], [(0, 6), (5, 8), (6, 2), (7, 5), (8, 3)], [(1, 3), (2, 2), (3, 4), (4, 6), (5, 5)], [(1, 8), (2, 3), (4, 4), (5, 2), (6, 5)]], ![[[65], [65, 144]], [[129], [96, 129]], [[6], [34], [17, 34]], [[34], [34, 260]]]⟩
def k4 : Cache := ![(recBits% 11 0x1a574aa94517a2b45286d0ca1542283d065a8b4d682ab554aa14728d518a2d4528950ea18f21e23c05b0b516829c530a594a28e5185b8b616a2d0570ad1582ac550a915029c530680ce1943205d0b61682c8580ac1001f83e0440841001f03c0740e01b),(recBits% 11 0x34ae94d28a2d4568a50da1942e85508a0f4196a2d25a2b41562aa552aa14728b514a1d431e43c6780b616b2d2538a694b294524a41461702dc5b0b415c2b4560aa1522a0538680ce198328640bc1742e05b0b41642c0560800fc1f03c0440841001f03a0700d81a),(recBits% 11 0x1a594ae94517a2d4528750da1942e84d08a0d4156a2d25a2b41562ab552aa14728d518a254428750c78cf11e13c05b0b496829c534a614b292520a394628a2dc5b0b415a2ac540a714c294340660c81782e05b0b215c2a84007e0f01102003a0700d819),(recBits% 11 0xd2ca554a694517a2d4528750da1942e84d08a0d4156a2d35a2b41562ab554aa55428e518a2d44a8850ea14f11e13c05acb51692d0534a614b29051ca31451702d85a0ae1562a4538a614a1a0338640bc1742d8590ac1542003f07c0881082003a0700d819)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x1d05a02a0d4084104a08c10816c4d212414448851020840a608911202124188289011222043085108148250490901101882e0340640b014), 4)
def d5 : Data := ⟨![[(2, 0), (3, 6), (5, 8), (6, 7), (8, 2)], [(1, 5), (2, 3), (4, 8), (6, 0), (8, 6)], [(1, 0), (3, 8), (4, 5), (5, 2), (7, 3)], [(3, 3), (4, 2), (5, 6), (6, 1), (7, 0)]], ![[[12], [260], [12, 33]], [[6], [258]], [[34], [34, 72]], [[144], [72, 144], [144, 264]]]⟩
def k5 : Cache := ![(recBits% 11 0x34ae95528a2d45686d0ba1542283d065a8b4d692d0558aa95428e51aa3145a8a510a1d432853c8784f016c2d45a0a614b294524a39451702dc5a8ae15a2ac550a914c294340670cc1942f05c0b61682c8580ae1582a83f07c0881082003a0700d81a),(recBits% 11 0xd2ba554a694517a2d45286d0ba0f41a82ad35a2b41562ab554aa55428e51aa3145a89510a1d432853c8788f09e02d85a8b494e29852ca394628a2e05b8b61682b8568ac1522a0538a614a1a0338640bc1742d8590b01582a84007e0f81e0210400740e01b),(recBits% 11 0x34b295d2aa514628bd16a2b4528750da1942684507a0cb4d68ad0556aa95428d518a2d43a8650a790f11e13c05b0b596829c530a594929051ca31451702d85a8b41582ac548a714c294340670ca1902f05d0b61642c0560aa1001f03c0440841001f03a0700d019),(recBits% 11 0xd2ca554a68c517a2d4568a50ea1b43285d0aa1141e835055a6b4155aaa552a3145a8a510a1d429e43c2780b616a2d2538a614a292518a28b816a2d0570ad1562a4540a614a1a0338660c81782e85c0b41642b8550800fc1f02204207c0f01d03806c0d019)]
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
def z6 : ℕ × Shade := ((recBits% 11 0x1d0750a1142184104a0840880ac452124148082504206300488901071c23804488610a210290510941201802e05a0680a814), 1)
def d6 : Data := ⟨![[(1, 8), (4, 2), (6, 7), (7, 6), (8, 3)], [(0, 5), (1, 7), (3, 4), (4, 8), (5, 6)], [(3, 8), (5, 4), (6, 6), (7, 5), (8, 0)], [(2, 8), (3, 2), (5, 5), (6, 3), (8, 6)]], ![[[130], [144]], [[18], [33]], [[72], [136], [36, 72]], [[72], [260], [20, 72]]]⟩
def k6 : Cache := ![(recBits% 11 0x695d29a5145e8b515a294368650ba1141e82ad45a0ab1552a9550a3145a8950ea19429e43c6784f016c2d65a4b414e29a52ca494828c2e05b8b616a2d0570ad1582a4540a614a1a0330640bc1742e0590b015c2a84007e0f81e83c0440841001f03806c0d019),(recBits% 11 0x34b295d28a3145e8b515a1d4368650aa1342283d065a8b49682ac556aa55428e51aa3145289510a18f19e23c2780b616b2d2538a694c294524a394616e2d85a8b415a2b0550a814e198328640bc1702c8570ac1001f83d0780881081e03a0700d81a),(recBits% 11 0x695d2aa5345a8ad14a1b43285d0aa1141e835055a8b4968ad0554aa54728c516a2944a8750a790f19e02d85a4a694b294524a414616e2d85a0ae15a2b0550a915029c528680ce1943205e0b816c2d0580ae1582a84007e0f81e8220420800f01d03806c0d019),(recBits% 11 0x695d2aa5145e8ad0da1942e85508a0f4156a2d35a4b45682ac556aa95428e518a2d45289510a1d432853c8784f016c2d0538a614b294524a39461702dc5a8ae15a2a8548a814c294338660ca1782e85b0b41642c0570ac1542003f07c0881082003e0740d81a)]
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
def z7 : ℕ × Shade := ((recBits% 11 0xd41a8108a10c1282102603b134828810520640a60891120210414710e11c024045886108128240460620b41601a0320580a814), 4)
def d7 : Data := ⟨![[(0, 1), (1, 7), (4, 6), (5, 3), (6, 0)], [(1, 0), (4, 1), (5, 6), (7, 3), (8, 7)], [(2, 3), (3, 8), (5, 2), (6, 7), (7, 5)], [(0, 0), (4, 8), (6, 6), (7, 7), (8, 1)]], ![[[66]], [], [[12], [72], [36, 72]], [[129], [257]]]⟩
def k7 : Cache := ![(recBits% 11 0xd2ca574a694518a2f45a8ad14a1d4368650aa1342283d065a8b4d68ad0558aad552a951ca354628a512a21431e23c2780b596a2d25a0a694c29051ca30b816c2d4570ac1542a4538a60ce1943205e0ba1682c8580ac1001f83e07a0f01102103c0740e01b),(recBits% 11 0x34ae94d28a2f45a8ad14a1b43285d08a0f41a82ad45a4b41562aa550a394628b512a19429e43c6784f016c2d65a8b496829c534a614929051ca31451702dc5a0ae15a2ac548a814c294340670cc1782e85c0b21602b8550800fc1f03d0780881081f03806c0d019),(recBits% 11 0x1a594ae95528a2f45a8ad0ea1b42e85509a1141e82ad35a2b4155aaa550a354628b514a2143a8650a790f09e02d45a0a714c296528a494628a2e05b8b515c2b4550a814c294340670cc1942e85c0b61682c8580ae1582a84007e0881082003e0740d81a),(recBits% 11 0xd2ba534a28bd16a2b45286d0ca1742a845075a8b49682aa552aa14728c516a2944a863c878cf09e02d85acb496829a52ca51492905185b8b616a2d0570ad1582a8548a814e298340670cc1782e85c0b41642c0570800fc1f03d0780881081f03c0740d81a)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y1.B4


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y1.B8
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [11, 56, 196, 336, 416]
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

def z8 : ℕ × Shade := ((recBits% 11 0x74142284308209c09808c4988b1048290111a0840c814c1922212420828e1124240450891101402504908e0c81882e0580680a814), 4)
def d8 : Data := ⟨![[(0, 7), (1, 8), (4, 5), (7, 0), (8, 3)], [(2, 0), (4, 7), (5, 6), (6, 5), (7, 2)], [(1, 0), (3, 3), (5, 1), (7, 5), (8, 6)], [(2, 2), (3, 1), (5, 3), (6, 6), (8, 5)]], ![[[17], [144], [34, 144]], [[36], [36, 144]], [[130], [12, 130], [130, 264]], [[12], [36]]]⟩
def k8 : Cache := ![(recBits% 11 0x695d2aa5345e8b514a1b43285508a0f41968ad0558aa95428e518a2944a8750c790f19e23c05b0b596a2d25a0a694c294524a414728c2e05b8b51682b8568ac15229c530680ce1943205e0ba1682c8580800fc1f03d0780881082003c0700d81a),(recBits% 11 0x69652ba554a28c517a2d45686d0ca1742a84d08a0f41a82ad35a4b4155aaa552aa146a8c516a294428650a790f09e02d85a8b496829c530a594a28e518a28b816a2b8568aa1522a0530680ce1982f05d0b41642c0570aa1001f83d0440841001f03a0700d81a),(recBits% 11 0x1a574aa94517a2d4568a50da1942e84506a0ab51692d0558aa95428e516a1d432853c878cf09e02d85acb516829c534a614929051ca31451702d45a0ae15a2ac548a814c1a0338650c81742e05b0b21602b8560aa0fc1f03c0440841001f03a0700d819),(recBits% 11 0x34ae95528a2f45a8ad0da1942e84507a0ab5169ad15a0ab155aaa550a3946a8c514a2543a8650a790f09e02d85a8b414e296528a494728c2dc5a8ae15a2ac550a9150298528680ce1982f05c0b61682c8580ae1582a84007c0881082003e0740e01a)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x3a0b4042182702a02c04624c4520a4044482cc11813004889010921041c70092114224428520a21402504808c0c41802e05a0b00c814), 3)
def d9 : Data := ⟨![[(0, 5), (4, 6), (5, 0), (6, 2), (8, 1)], [(0, 6), (1, 1), (2, 5), (3, 0), (5, 8)], [(2, 0), (4, 8), (6, 1), (7, 7), (8, 6)], [(1, 0), (3, 6), (6, 4), (7, 2), (8, 7)]], ![[[33]], [[5], [34], [34, 72]], [[20], [260], [96, 260]], [[136], [258], [264]]]⟩
def k9 : Cache := ![(recBits% 11 0x34aa94d28a2f45a8ad14a1b43285d0aa1141e832d45a6b49682ac556aa954aa851ca354628b514a25442863c8784f016c2d45a4a714c296528a494728c2e05b8b51682b8568aa152298340670cc1902f05d0b81642c0570800fc1f03d0780881001f03c0700d81a),(recBits% 11 0x34b295529a5145e8ad14a1d4368650aa1342283d065a8b4d692d15a0ab1552a9550a354628a512a1d431e33c4784f016c2d25a0a714d298528a414728c2dc5a8b415a2b0540a714c1a0338650c81782e85a0b21602b8560800f41e0220420780e81c),(recBits% 11 0x34ae95529a5145e8b50da1942e85508a0f41a82ad45a4b41562aa552aa14728c514a2543a863c8784f016c2d65a4b414e29a52ca51492905145c0b716c2d4568ac1562a8548a814e298528680cc1782e85c0b41642c0570aa1001f83e07a0881082003e0740e01a),(recBits% 11 0x1a554a28bd16a2b45286d0ba1141e835055a8b4968ad0558aa14728c516a2543a863c6784f016c2d65a0a714d296524a414628a2e05b8b51682b8568ac15229c530a50ce198328640bc1742e05b0b21602b0550800fc1f03c0440800f81d03806c0d019)]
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
def z10 : ℕ × Shade := ((recBits% 11 0x35021141282304205c05622909202224428810520940e608c0980214418828e21c22444808910c2102984a092120230320600b416018), 6)
def d10 : Data := ⟨![[(0, 7), (3, 1), (4, 0), (6, 5), (8, 3)], [(0, 1), (3, 2), (6, 3), (7, 4), (8, 5)], [(1, 5), (3, 8), (4, 3), (5, 4), (7, 1)], [(2, 4), (4, 2), (5, 1), (6, 8), (7, 3)]], ![[[72], [72, 257], [72, 260]], [[257], [264], [66, 257]], [[144], [144, 264]], [[20], [36]]]⟩
def k10 : Cache := ![(recBits% 11 0x1a574aa94517a2d45686d0ca1742a84507a0cb5168ad0558aad5528e51aa3145a8a512a2143a863c8788f096c2d0538a614b294524a394616e2d85a8b415c2b4560ab1542a4538a60d019c328640bc1742d8590b01582003e0780881082003c0740e01a),(recBits% 11 0xd2aa5145e8b515a294368650ba1542283ad25a2b41562aa550a394628b514a2543a863c878cf09e02d85acb414e296528a494828c2e05b8b51682b8568ac1542a0538a60d019c330650c81782e85c0b61682c8570ac0fc1f03c0440841001f03a0700d81a),(recBits% 11 0x1a594aa94518a2f45a8ad14a1d43686509a1141e835055a6b4555aaa550a354628b510a1d429e43c4784f016c2d65a8b414e29852ca494828e518a28b816a2d0570ac1562a4538a60d019c3205e0ba16c2c8560aa1001f83e0420800f81d03806c0d019),(recBits% 11 0xd2ca574aa94d18a2f45a8ad0ea1942e85509a1141e82ad35a4b4155aaa552aa146a8c516a2943a8650a790f09e02d85a8b496829c530a594928e518a28b716a2b8568aa1522a0530a50d01982f05d0b81682c8580ae1001f83e07a0881081f03a0700d81a)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x6a0d4084104a08c0a80d016023124808891020a41282103981244484858e21c238048890114224430530941202304505a0600b014), 7)
def d11 : Data := ⟨![[(0, 3), (4, 0), (5, 8), (7, 2), (8, 5)], [(0, 1), (1, 3), (6, 5), (7, 6), (8, 2)], [(3, 4), (4, 2), (5, 5), (7, 3), (8, 8)], [(1, 0), (2, 2), (3, 3), (4, 4), (6, 1)]], ![[[129], [18, 129]], [], [[136], [20, 136]], [[6], [12], [12, 144]]]⟩
def k11 : Cache := ![(recBits% 11 0xd2ba554a694517a2d4568a50da1942e85508a0f4196a2d25a0aa954aa851ca3145a8a512a18f21e13c05b0b596a2d25a0a714d296528a494828e2e05b8b515c2b4558aa1522a0530680ce1902e85c0b41642c0570800fc1f03c0440841001f03c0700d81a),(recBits% 11 0xd2ba554a68b515a294368650aa1141e832d45a4b45562a9550a394628a512a1d431e33c2780b61692d0538a694a292520a30b816e2d85a0ae1582a8548a814e298340670cc1943205e0ba1682c8570ac1001f83e07a0f0110210400740e01a),(recBits% 11 0x34ae95529a2f45a8ad14a1b43285d08a0f41a82ad45a4b41562a951ca3145a8a50ea19429e43c6780b616b2d45a4a694c296528a494828e518a28b816a2d0570ad1562a8548a814c19c330640bc1742d0590b015c2a84007e0f81e8220420800f81e03a0700d019),(recBits% 11 0x1a574a694518a2f45a8a50ea1942e84d08a0f41a82ad25a2b41562ab552aa14728d518a2d44a8850ea19429e33c4780b59692d0534a614b29051ca30b816e2d0570ad1582ac548a714c294340660c81782e05b0b215c2b0550800fc1082003a0700d819)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y1.B8


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y1.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [11, 56, 196, 336, 416]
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

def z12 : ℕ × Shade := ((recBits% 11 0x3a0ea0c2184104a08c0a808c458824248288105209410608c012224248084107124244480891102182804b08c1101902e05a0680c015), 6)
def d12 : Data := ⟨![[(1, 0), (3, 8), (5, 1), (6, 4), (7, 2)], [(0, 3), (1, 2), (4, 4), (6, 0), (8, 7)], [(2, 8), (3, 5), (4, 3), (5, 2), (8, 0)], [(2, 0), (3, 2), (4, 7), (7, 4), (8, 5)]], ![[[66], [136], [136, 258]], [[258], [65, 258], [129, 258]], [[264], [5, 264], [36, 264]], [[12], [12, 17]]]⟩
def k12 : Cache := ![(recBits% 11 0x1a594ae95528a3145e8b515a2943a8650ba13422835055a6b4968ad0556aa146a8c516a2143a863c8784f016c2d45a0a714b29251ca28b816e2d45a0ae15a2ac548a614a1a0338650c81782e85c0b21602b8560aa1001f03c0440841001f03806c0d019),(recBits% 11 0x34ae95529a2f45a8ad14a1b42a84507a0cb5169ad15a0ab155aaa552aa146a8c514a2543a863c8788f09e02d45a4b414e298528a494728c2dc5b0b51682b8568ac1522a0530680ce1943205e0ba1682c8580ac1001f83d0780881082003c0740e01b),(recBits% 11 0x695d28a2f45a8ad0da1942e85508a0f41a82ad45a6b45682ac556aa95428e51aa3145a8a510a1d432853c8788f016c2d65a8b414e29a530a594a292520a39461702d85a8ae1562a8548a714c294340670ca1782e85b0b21602a84007e0f8110210400740d81a),(recBits% 11 0x1a574aa94517a2d4568650ba1542283d06a0ab5168ad0558aa95428e516a2944a8750c78cf11e13c05b0b596829c534a614b294524a414728c5145c0b716a2b8568ac1562a8548a714c294340670ca1782e85b0b41602b0550800f81082003e0740e01b)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x1d05a074054284508609c0880d0118824248288510207302600911202144248310520838c4888a094120228440640c41802d0320600b015), 8)
def d13 : Data := ⟨![[(2, 5), (3, 1), (5, 6), (7, 4), (8, 2)], [(0, 1), (3, 4), (4, 2), (5, 5), (6, 0)], [(2, 4), (4, 7), (5, 1), (7, 2), (8, 3)], [(0, 4), (1, 7), (3, 0), (4, 1), (6, 2)]], ![[[36], [264], [36, 136]], [[33], [72], [17, 72]], [[36], [17, 36]], [[65], [20, 65]]]⟩
def k13 : Cache := ![(recBits% 11 0xd2ba5145e8b515a1b43285508a0f4196a2d15a0ab1552a851ca3145a8a512a1d432853c878cf09e02d85acb514e29a52ca514929051ca314516e2d4570ab1542a4540a614a1a0338660ca1782e85c0b61642c0570ac1542003f07c0881082003e0740e01a),(recBits% 11 0x69652ba554a28c517a2d4568a50ea1b43285d09a0f4196a2d35a2b41562ab554aa146a8c516a2944a8850ea18f11e13c05a8b414d29852ca514828e5185c0b51682b8560aa14e298338650c81782d85a0b21602b04007e0f81e0220420800f81e03a0700d81a),(recBits% 11 0x695d2aa534a28bd16a2b43685d0aa1141e835055a8b49682aa552aa14728c516a2944a8750ca14f19e13c05b0b596a2d25a0a714d29852ca514929051ca28b816a2b8568ab1522a0530a50d019c3305e0ba1702d0580ae1542003f07c0841001f03a0700d81a),(recBits% 11 0xd2ca574a694518a2f45a8ad14a1d43285509a1141e832d45a4b45682ac556aa55428e51aa2944a8850ea18f19e23c2780b59692d0534a614a29051c5b8b616a2d0570ad1582a4540a60d01943205e0b81682c8570ac1001f83c0440841001e03a0700d81a)]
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
def z14 : ℕ × Shade := ((recBits% 11 0x3a0b40d428470460840a81302202b1148490520220416815021823026009112121038470092120224430530880b81601a0320580a814), 1)
def d14 : Data := ⟨![[(1, 4), (4, 2), (5, 0), (6, 8), (7, 5)], [(0, 6), (2, 4), (3, 2), (6, 5), (7, 0)], [(0, 8), (1, 3), (3, 7), (4, 5), (7, 4)], [(3, 4), (4, 6), (5, 8), (6, 3), (8, 0)]], ![[[18], [34], [130]], [[12], [65], [72]], [[129], [130], [144]], [[72], [264]]]⟩
def k14 : Cache := ![(recBits% 11 0xd2ca554a694518a2f45a8ad14a1d4368650ba1342283d055a6b49682ab554aa55428c516a2143a8650a790f09e02d85a8b496829c530a594928c5145b8b51682b8568a9150298340660c81782e8590b015c2a84007e0f41e0220420800f81d03806c0d019),(recBits% 11 0x1a594ae94d28a3145e8b514a1d4368650ba15426845065a6b4968ad0556aa55428d518a2d4528850ea18f21e23c2780b616929c530a594a28e5185c0b61682b8568ab1542a4540a70d019c330640ba1702d85a0b21602b85607e0f0110210400740e01b),(recBits% 11 0x69652ba534628bd16a2943a86d0aa1342283d065a2b4155aa9550a354628850e790f19e13c05b0b59692d0538a694c294524a414728c2e05b0b51682b8568ac1542a0538a60d01983285e0b81682c8570ac1001f83d0780881082003c0740e01a),(recBits% 11 0x695d29a2d4568a50da1942e85508a0f41a82ad45a6b49682ac556aa954a8e51aa2d4528950ea19429e43c2780b616a29c530a594a28e518a28b816e2d45a0ae15a2ac550a9150298340670c81742e05a0b21602b85507e0f81e8220420800f01d03806c0d019)]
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
def z15 : ℕ × Shade := ((recBits% 11 0x3a0b40d41845046084074868850520840c815021822444849010b20838870091110140250490901181982d0580680b015), 8)
def d15 : Data := ⟨![[(1, 2), (3, 6), (4, 3), (5, 7), (8, 5)], [(0, 2), (1, 6), (3, 0), (6, 3), (7, 4)], [(2, 7), (4, 6), (5, 3), (6, 5), (8, 1)], [(2, 5), (4, 0), (6, 6), (7, 1), (8, 7)]], ![[[18], [18, 264]], [[136]], [[20], [260], [20, 96]], [[20], [20, 72]]]⟩
def k15 : Cache := ![(recBits% 11 0x34ae95528a2f4568a50da1942e84507a0d4156a2d35a2b41562ab554a354628b512a1d432853c8788f09e02d85a8b414e29a530a594929051ca31451702d85a8ae1582ac548a714c294340670ca1902f05b0b21602b0550800fc1f03c0440841001f03a0700d819),(recBits% 11 0x34ae94d28a3145a8ad14a1d43685509a1141e832d35a4b45682ab552a354628a510a1d431e23c2780b61692d0538a614a29251ca30b816e2d85a8ae15a2b0550a9150298340670cc1943205e0ba1702d0580ae1582003f07a0f01082003c0740e01b),(recBits% 11 0x695d2aa534a28bd15a1b43285d0aa1141e835055a8b4d692d0558aad552a9550a394628b514a254428750c790f09e02d85a8b494e29852ca514728c5145c0b716a2b4558aa1522a0530a50ce1982f05d0b81642c0570aa1001f83e07a0881082003e0740e01b),(recBits% 11 0xd2ba554a694517a2d45686d0ca1542283d06a0ab51692d0558aa954aa851ca3145a8750ca14f21e33c2780b59692d0538a694b294524a31451702dc5b0b515c2b0558aa1522a0538a50d01982e85c0b41642c0570aa1001f83e07a0881082003e0740e01a)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y1.B12
