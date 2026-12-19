module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y7.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [56, 196, 268, 336, 416]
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

def z0 : ℕ × Shade := ((recBits% 11 0xe83a850ca18c0a8130220340462090520222412604c012120c414820e21c2380440860a4140258450540a01201903005c0700d), 1)
def d0 : Data := ⟨![[(2, 4), (3, 0), (4, 6), (6, 5), (8, 2)], [(2, 7), (3, 3), (5, 6), (6, 8), (7, 5)], [(1, 4), (4, 0), (5, 5), (6, 6), (7, 7)], [(0, 3), (3, 8), (5, 2), (7, 6), (8, 0)]], ![[[20], [72], [20, 72]], [[96], [20, 96]], [[66]], [[129], [72, 129]]]⟩
def k0 : Cache := ![(recBits% 11 0x34368650ba1541e835055a8b4d68ad0558aad5528d518a2d45289510a1d429e43c4784f016a2d0538a614a29251ca31451702dc5b0ae15a2b0558aa1522a0538a60d01942f05d0b61682c0560aa0d81a0320620c01782d0440841001f03a0700d81a0260480800f),(recBits% 11 0x68750da1942e84507a0d41569ad25a0aad552a851aa3145a8a510a1d432853c8780b616a2d0538a614b294524a39461702dc5a8ae15a2ac550a9150298528670cc1942f05c0b61682c8580ae1582a8350680c81883005e0b4110210400740d81a0260480800f),(recBits% 11 0x686d0ca1742684506a0ab4d692d0556aa954a8d518a2d4428750a790f09e02d85a8b496829c530a394628a2e05b8b415c2b4558a9150298340670c81782e85c0b21602b85506c0d4198310600bc1702d0440841001f03a0700d81a03204c08810),(recBits% 11 0x34368650ba1542283d065a8b4968aac554aa14728b514a1d431e43c6784b616b2d0534a614b294524a414728c2dc5a8b415c2b4558aa1522a0530680ce198328640bc1742e05a0b21602b03606a0d0190310600bc1102104007c0e81c03604c08810)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x3a02a14328630c20540880b01188b1048490111a0a41282103205242428849062083887089212022443085108144258290500980b80c), 5)
def d1 : Data := ⟨![[(2, 1), (5, 3), (6, 7), (7, 0), (8, 8)], [(3, 1), (4, 3), (5, 4), (6, 8), (8, 2)], [(1, 4), (3, 0), (4, 1), (5, 8), (8, 6)], [(0, 2), (2, 6), (4, 7), (7, 4), (8, 0)]], ![[[96], [5, 96]], [[72]], [[18]], [[17], [20], [129]]]⟩
def k1 : Cache := ![(recBits% 11 0x1a1b43285d0aa1141e82ad45a4b45682aa552aa14728b514a2543a8650a790f016c2d65a4b414e29a52ca5149290518a28b816e2d8570ad1582a8548a814a1a0338660ca1742e05b0b41642b8560aa0d81a8340640c41802f05c0b41102003e0700d81a02604808810),(recBits% 11 0xd0da1942e85508a0f4156a2d35a4b41562aa552a3946a8c516a2944a8850ea19429e43c2780b516929c530a594a29251ca31451702dc5a8b415a2ac550a9150298528670cc1902f05c0b41642c0570aa0d81a8340620c0170220420800f81e03a06c0d01902604808810),(recBits% 11 0xd0da1942e84507a0d4156a2d35a2b41562aa550a3946a8c516a2143a8650a790f11e02d85acb516829a530a594929051ca31451702d85a8b415c2b0558a914e298528680ce1943205e0b61642c05506c0d41a0310600bc110210400740d81a03204c09010),(recBits% 11 0x1a1b43285d0aa1141e832d45a2b41562aa552aa14728b514a25439e33c4784f016c2d65a8b494e29a530a514929051ca30b816e2d85a0ae15a2b0558a9150298340670bc1742d85a0b01581b0350680cc1903105e0b81082003c0740e01b02604808810)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x6a1c3281502202c04624c452124044082903205408608c0121214424840e21c23804889011422443050092120228260480640b80c), 5)
def d2 : Data := ⟨![[(3, 8), (4, 4), (5, 2), (6, 3), (8, 6)], [(1, 8), (2, 7), (3, 6), (4, 0), (8, 2)], [(0, 6), (3, 3), (5, 8), (7, 2), (8, 7)], [(2, 0), (4, 6), (5, 1), (6, 4), (7, 3)]], ![[[72]], [[6], [10]], [[129], [257], [36, 129]], [[20], [36], [20, 130]]]⟩
def k2 : Cache := ![(recBits% 11 0xd0da1942e85507a0d4156a2d35a4b41562ab554aa54728d518a2944a8850ea19429e43c2780b616929c530a594a29251ca31451702d45a0ad1562a8548a814a1a0338660c81782e05a0b21602a83606a0d0198310600bc1702204207c0f01d03806c0d0130240440800f),(recBits% 11 0x686d0ca1742283d06a0ab51692d15a0ab155aa9550a3946a8c516a254428750a790f19e23c2780b59692d0538a694c29251ca31451702dc5b0b415c2b4558a915029c530a50d01983205e0b816c2b8560aa0d8198310600b8168210400740e01b02604808810),(recBits% 11 0xd0da1942e85508a0eb51692d15a0ab1552a851ca3145a8a50ea18f21e33c2780b616a2d0534a614b294524a414728c2e05b8b415c2b4558a9150298340670cc1943205e0ba1702d0590ae1581b0350680c81883005e0881001f03c0740e01a02604808810),(recBits% 11 0x68750da1942e85508a0f41a82ad35a4b4155aa9550a3145a8a510a1d432853c8784f016c2d45a4b414e29852ca514928e5185b8b515c2b4550a914c294340670ba1702d0590b015c2a83606a0d0198310600bc1702d0440841001f03a0700d81a0260480800f)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x7415408650c61840a812c498824248282102a043024849010a212420838e3124244450881081242404608a1101482604806c0a80e), 1)
def d3 : Data := ⟨![[(1, 0), (4, 4), (5, 7), (7, 2), (8, 5)], [(2, 4), (4, 2), (6, 6), (7, 7), (8, 8)], [(0, 6), (3, 4), (5, 3), (7, 8), (8, 2)], [(3, 6), (4, 5), (5, 0), (6, 4), (8, 3)]], ![[[34], [34, 144]], [[144], [6, 144]], [[129], [10, 129]], [[72], [20, 72], [34, 72]]]⟩
def k3 : Cache := ![(recBits% 11 0x1a1b43285d08a0f4196a2d25a0ab1552a951ca3145a8950ea19429e43c2780b616b2d45a4b414e29a52ca494828e518a28b816e2d45a0ad1562a4540a614a1a0338660bc1742e0590b01541b0340660c01782e05a0881082003e0740d81a03204c09011),(recBits% 11 0x1a1b42e85508a0f41a82ad45a0ab1552a9550a394628b514a2543a8650a790f19e02d85acb496829c52ca514828c5145c0b716a2b8568ac1562a8548a814e298528680ce1982f05d0b81682c8570aa0d81a8340640c41802f05c0b41082003e0740e01b02604808810),(recBits% 11 0x34368650ba1141e832d45a4b45562aa550a394628b514a25431e33c2780b616b2d0538a694c296528a494728c2e05b8b515c2b4558aa1522a0530680ce198328640bc1742d85a0b21602b85606a0d0190310600bc1102003e0780e01b03404c09011),(recBits% 11 0x34368650ba1141a82ad45a6b49562ab552a3946a8c516a294428750ca14f21e13c05a8b494e29852ca514928e518a28b816e2d4570ad1542a4540a614a1a0338640ba1702d0590b015c2a83606a0d0198310600bc1102104007c0f01d03806c0d0190260440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y7.B0
