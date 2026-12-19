module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y9.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [100, 152, 259, 336, 416]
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

def z4 : ℕ × Shade := ((recBits% 11 0xe81d0150aa0d4084504a0840c604c01312614268249010a21241c600a2142280458860a4128240450620981201a0320600a814), 2)
def d4 : Data := ⟨![[(0, 7), (3, 3), (4, 0), (5, 6), (8, 8)], [(1, 3), (2, 1), (4, 8), (7, 7), (8, 6)], [(2, 6), (3, 8), (5, 5), (6, 3), (7, 4)], [(0, 6), (1, 4), (4, 3), (7, 1), (8, 0)]], ![[[40]], [[6], [132], [66, 132]], [[132], [192]], [[129], [18, 129], [20, 129]]]⟩
def k4 : Cache := ![(recBits% 11 0x695d2aa5145e8b515a28f11e1bc2782f014ba9652aa514728d518a2d45289510a18b616b2d45a0a714c296528a414728c3d0788f0198328560ab1542a4538a60d019c328640bc1742d85a0b21602b04007e0f81e03606a0c81883005e0881082003e0740e01b),(recBits% 11 0x695d2aa534a28bd16a28f11e13c1780a614a28e518a2d44a8750ca14b616b2d45a0a694c296524a414628a3d0798f0198328648c815c2b4558a915029c530a50d019c3205e0ba16c2c8580ac1542003f07c0f01b0350680cc1883005e0b8168220400740e01b),(recBits% 11 0xd2ba554a28c517a2af05e029752ca354628b514a2143a8650a5b0b516829c530a594928e5147a0f31e23c0660cb1902b8568aa150298528670cc1942f05d0b61682c8580ae1582a84007e0f81b0350680c81883005a0881082003e0740d81a),(recBits% 11 0x695d2aa5145e8b515a28f11e13c1780a614b295528a394628a50ea18b616a2d25a0a714d298524a414728c3d0788f019832c650c91902b8568ac1542a4540a70d019c3205e0ba1682c8580ac1001f83e07a0f01a8340640c41802f05c0881082003c0740e01a)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x3a0ea042284308206b02602c0131211410644c8123214424831041822885088a1081482884a090118228440640c0128240340640c016), 1)
def d5 : Data := ⟨![[(0, 6), (3, 2), (4, 8), (7, 5), (8, 3)], [(1, 8), (4, 3), (5, 7), (6, 0), (8, 4)], [(0, 8), (1, 3), (5, 0), (6, 2), (8, 5)], [(4, 0), (5, 5), (6, 4), (7, 3), (8, 6)]], ![[[9], [9, 18]], [[34]], [[65], [10, 65], [34, 65]], []]⟩
def k5 : Cache := ![(recBits% 11 0xd2ba554a28bd16a2b451e23c2782f014c296528a394628b514a2543a862d85acb414e29a530a594928e5187a0f31e0330658ca15c2b4560ab1542a4540a714c1a0338650bc16c2d0590b01582003e0780d81a8340640c0178220420800f81e03a0700d81a),(recBits% 11 0x695d29a5145a8ad14788f05e029852ea594aa9451ca354628b512a1d432852d85a8b494e29852ca494728c5147a0f31e0330658c91902b4558a9150298528680ce1983205e0ba1702c8580aa1001f83e07a0f01b0340660c41802f05a0881081f03806c0d019),(recBits% 11 0xd2ba554a694517a2b451e23c2782f014c29652aa514728d518a2944a8850c5b0b516929c530a514728c3d0788f019832c648c815c2b4550a9150298340670cc1943205d0b81682c8580ae1581f83e07a0f01b0350640c41802f0440841001e03a0700d81a),(recBits% 11 0x34ae95529a5145e8b515788f05e029852ca554a28e518a2d4528950ea18b616b2d25a0a694b294524a41451e83cc790cb194320570ad1542a4540a714a19c330650bc1742e0590b015c2b04007e0f81e03606a0d01983105e0b8168220420800f81e03a0700d019)]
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
def z6 : ℕ × Shade := ((recBits% 11 0x741d42a8108a10c12823042062624c298109211412819021912444248410620a3046008a112220430520941241802a05009c0a814), 5)
def d6 : Data := ⟨![[(1, 8), (4, 1), (6, 7), (7, 3), (8, 2)], [(1, 4), (3, 2), (5, 1), (6, 8), (8, 0)], [(2, 8), (4, 2), (5, 6), (6, 1), (7, 4)], [(0, 2), (3, 3), (4, 8), (7, 1), (8, 4)]], ![[[66], [130]], [[40], [72], [40, 66]], [[20], [132], [20, 65]], [[9]]]⟩
def k6 : Cache := ![(recBits% 11 0xd2ba554a694517a2b451e23c1780a614b295528a3145a8950ea194296c2d65a4b414e296524a414628a3d0790f019832c650c91902b8568ab1522a0538a614a1a0338660c81782e85c0b21602b8550800fc1f03c06c0d41a0330620c01782e0440841001f03a06c0d019),(recBits% 11 0xd2ba554a28bd16a2b451e13c1780a614ba9652aa514728d518a254428750ca14b616a29c530a594928e518a28f41e63c4780cb1902b8568ab1522a0530680ce1983285e0ba1702d8580ae1582a84007e0f01b0350680c41782d0420800f81d03806c0d019),(recBits% 11 0xd2ca574a694518a2f45a8abc2782f014ba9551aa314528850ea194296a2d25a0a714c296528a494628a3d0798f019832c648c815c2b4558aa150298528670cc1782e85a0b21602b8550800f81e83606a0d0198320620c01782e0440841001f03a0700d81a),(recBits% 11 0x695d2aa5145e8b515a28f11e13c1780a614b295528a394628b512a1d4316b2d45a0a714d298528a494828e5187a0f31e0330658ca1902b8568ac1562a8540a714c19c328640bc1742d85a0b21602b04007c0f01b0350680c8188300440841001f03c0740e01b)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x1a8308e08c1081d036063016009890921141482102192320428838c01442845008b10a14c2484808c1141802a05209412019), 2)
def d7 : Data := ⟨![[(1, 0), (2, 7), (5, 4), (6, 6), (8, 5)], [(0, 5), (2, 4), (4, 7), (7, 8), (8, 6)], [(0, 4), (4, 5), (5, 3), (7, 7), (8, 1)], [(3, 5), (4, 0), (5, 6), (6, 1), (8, 4)]], ![[[66], [66, 260]], [[17], [20], [132]], [[48], [129], [18, 129]], [[48], [72], [48, 264]]]⟩
def k7 : Cache := ![(recBits% 11 0x34ae95529a5145e8b514788f09e0bc0530a594a28d518a2d44a8850ea194296c2d45a4a714b29251ca31451e83cc788f019832c640ae15a2ac548a814c294340670cc1902f05d0b816c2c8570ac1542003f07c0f01b0340660c41802f05c0b4110210400740e01b),(recBits% 11 0xd2aa534a28bd16a28f11e13c1780a594a28e518a2d44a8750c5b0b596a2d25a0a714d298528a494728c3d0798f11e0330658c91902b8560ab1542a4540a714c1a03205e0ba16c2d0580ac1001f83e0780d41a0330640c41802f05c0881082003c0740e01b),(recBits% 11 0x34ae95529a5145e8ad14788f05e029852ca554a28e518a2943a862d85acb51692d0538a694c296524a414728c3cc780cc192320570ad1562a8548a814c1a0338660c81782e85a0b21602b83f07c0f41e03606a0d0198320620c0170220420800f81e03a0700d81a),(recBits% 11 0x34ae95529a2f45a8ad14788f09e0bc0530a5d4aa9451ca354628b512a1d432852d85a8a614b294524a394628a3d0780cc196324570ad1562a8548a814c294340670cc1902f05d0b81682c8580aa1001f03d06c0d4198310600bc170220420800f81e03a0700d819)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y9.B4
