module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y1.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0xe82d0350610c2082701a02c04622c412122244288104206408608c09802404288410712422c428840a41442804a0921101903005c0640b015), 7)
def d16 : Data := ⟨![[(0, 2), (2, 0), (5, 1), (6, 6), (8, 5)], [(2, 1), (3, 6), (5, 2), (6, 0), (7, 8)], [(1, 3), (3, 2), (4, 8), (6, 4), (7, 0)], [(0, 0), (3, 8), (4, 3), (7, 2), (8, 1)]], ![[[5]], [[72], [34, 72]], [[144], [6, 144], [144, 264]], [[17], [264], [129, 264]]]⟩
def k16 : Cache := ![(recBits% 11 0x34ae95529a5145e8b514a1b43285508a0f4196a2d35a4b45682ac556aa954aa851ca3545a8a510a1d431e43c2780b61692d0530a594a29251ca30b816e2d0570ad1562a8548a814c1a0338660c81782e05b0b41642c05607e0f81e0220420800e81b),(recBits% 11 0xd2ca574aa94517a2d4568750ca1742a84d08a0f41a82ad35a4b45682ab554aa146a8c516a2143a8650a790f09e02d85a8a714c296528a394628a2e05b8b515a2ac550a9150298528680ce1983285e0ba1702d0590b015c2b04007e0f81102103e0740e01b),(recBits% 11 0x69652ba554628bd15a294368650ba1342283d06a0ab45682ab554aa146a8c516a2143a8650a790f11e13c05b0b516829c530a594928c5145c0b616a2d0570ad1562a4540a714c1a0338650c81782e85b0b21602b0550800fc1f03c0440841001d03806c0d019),(recBits% 11 0xd2ba5145e8b514a1b43285d08a0f4196a2d15a0ab1552a8518a2d4528950ea18f21e33c4784f016b2d45a0a714d29852ca514929051c5c0b716c2d45a0ae15a2b0550a9150298340670ca1902f05d0b61682c0560800fc1f03c0440800f81e03a0700d81a)]
theorem table16 : correct roots z16.1 d16 k16 = true := by decide +kernel
theorem single16 : fast roots z16.1 z16.2 d16 k16 1 = true := by decide +kernel
def q16 := quick z16.1 z16.2 d16 k16 2
theorem step16_0 : (pairRows.take 40).all q16 = true := by decide +kernel
theorem step16_1 : ((pairRows.drop 40).take 40).all q16 = true := by decide +kernel
theorem step16_2 : ((pairRows.drop 40).drop 40).all q16 = true := by decide +kernel
theorem double16 : fast roots z16.1 z16.2 d16 k16 2 = true := by
  change pairRows.all q16 = true
  apply joinRows 40 step16_0
  apply joinRows 40 step16_1
  exact step16_2

theorem tray16 : OddFour.Cells.check roots z16.1 z16.2 d16 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table16 single16 double16
theorem pass16 : certifyFull roots z16.1 z16.2 d16 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray16,by decide +kernel⟩
theorem ready16 : readyFull (base roots) (OddTwo.Small.colour z16.1) z16.2 := wordFull lab tri pass16
def z17 : ℕ × Shade := ((recBits% 11 0x3a06a0412823026044066248891020b40c815021823026009190920c410708e0126220290510a0128240470620b816814), 0)
def d17 : Data := ⟨![[(0, 3), (3, 1), (4, 2), (5, 5), (8, 8)], [(3, 7), (4, 6), (5, 4), (7, 1), (8, 5)], [(1, 7), (2, 5), (3, 4), (5, 6), (7, 3)], [(0, 2), (4, 4), (6, 3), (7, 6), (8, 7)]], ![[[17], [17, 34], [17, 136]], [[136]], [[136], [34, 136], [96, 136]], [[129], [257]]]⟩
def k17 : Cache := ![(recBits% 11 0x34ae95528a2f45a8ad14a1b43285d08a0f4196a2d35a2b41562aa550a354628b514a254428750c790f11e13c05acb516829c534a594a29251ca30b616a2d0570ac1542a4538a60d019c328640bc16c2d0580ac1001f83c0440841001f03c0740e01b),(recBits% 11 0x34ae95529a2f45a8a50da1942e85508a0d4156a2d25a0aa954a8e518a2d4528950ea18f21e33c25b0b596a2d2538a694c296528a414728c5145c0b716a2d0570ab1542a4540a614a1a0338660ba1702d0590b015c2a84007e0f81e8220420800f81e03a06c0d019),(recBits% 11 0x1a594ae94d28a3145a8a50da1942e84d08a0d41569ad25a2b4155aa851aa3145a8850ea18f21e23c25b0b59692d0538a694c296524a414728a2e05b0b415c2b0558a914e298528680ce1982f05d0b81642c0570ac1542003f0780881082003a0700d819),(recBits% 11 0x34ae95529a5145a8ad14a1b42e85508a0eb51692d0558aa954aa851ca3145a8a50ea18f19e13c05b0b59692d0538a694b292520a30b816e2d85a8b415c2b4560ab1542a4540a714c19c330640bc1742e05a0b21602b84007e0f81e8220420800f81e03a0700d81a)]
theorem table17 : correct roots z17.1 d17 k17 = true := by decide +kernel
theorem single17 : fast roots z17.1 z17.2 d17 k17 1 = true := by decide +kernel
def q17 := quick z17.1 z17.2 d17 k17 2
theorem step17_0 : (pairRows.take 40).all q17 = true := by decide +kernel
theorem step17_1 : ((pairRows.drop 40).take 40).all q17 = true := by decide +kernel
theorem step17_2 : ((pairRows.drop 40).drop 40).all q17 = true := by decide +kernel
theorem double17 : fast roots z17.1 z17.2 d17 k17 2 = true := by
  change pairRows.all q17 = true
  apply joinRows 40 step17_0
  apply joinRows 40 step17_1
  exact step17_2

theorem tray17 : OddFour.Cells.check roots z17.1 z17.2 d17 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17 single17 double17
theorem pass17 : certifyFull roots z17.1 z17.2 d17 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray17,by decide +kernel⟩
theorem ready17 : readyFull (base roots) (OddTwo.Small.colour z17.1) z17.2 := wordFull lab tri pass17
def z18 : ℕ × Shade := ((recBits% 11 0x3a0b40542a8304205407626909112214084888510921041470892122220430510a012c230450880c81883005a0b00d018), 0)
def d18 : Data := ⟨![[(2, 2), (3, 5), (5, 3), (6, 1), (7, 7)], [(1, 6), (2, 4), (5, 8), (6, 3), (8, 2)], [(0, 6), (3, 1), (5, 7), (7, 2), (8, 3)], [(0, 5), (1, 2), (3, 8), (7, 3), (8, 7)]], ![[[12], [12, 34]], [[36], [258], [36, 65]], [[129], [136]], [[257]]]⟩
def k18 : Cache := ![(recBits% 11 0x69652ba554a28c516a2b43a86d0ca1742a84d08a0f41a82ad35a4b45682ab554aa146a8c516a2943a8650a790f09e02d85a8b414c296528a494728c2e05b8b515c2ac550a9150298528680ce1942f05d0b816c2d0580ae1582a83f07c0881082003a0700d81a),(recBits% 11 0x34ae95529a5145e8b514a1b43284506a0ab5169ad25a0ab155aaa552a3946a8c516a254428750ca14f21e13c05b0b516829c530a594728c5145c0b715c2b4558a9150294340660c81782e85b0b21602b8560aa1001f83e0780881082003a0700d819),(recBits% 11 0xd2ba554a28bd16a294368650ba1542283d065a8b4968ad0558aa94728c516a2944a873c878cf09e02d85acb516829c534a594a29251ca30b816e2d4570ad1542a4540a60ce198328640bc1742e05b0b41642c0560800fc1e0220420800f81e03a0700d81a),(recBits% 11 0xd2ba534a28bd16a2b45286d0ca15422832d45a4b45682ac552aa14728c514a2543a863c878cf11e13c05b0b59692d0534a614a292520a38b816e2d85a8b415c2b4560aa1522a0538a60d0198328640bc1742d0580ae1581f83d0780881082003a0700d81a)]
theorem table18 : correct roots z18.1 d18 k18 = true := by decide +kernel
theorem single18 : fast roots z18.1 z18.2 d18 k18 1 = true := by decide +kernel
def q18 := quick z18.1 z18.2 d18 k18 2
theorem step18_0 : (pairRows.take 40).all q18 = true := by decide +kernel
theorem step18_1 : ((pairRows.drop 40).take 40).all q18 = true := by decide +kernel
theorem step18_2 : ((pairRows.drop 40).drop 40).all q18 = true := by decide +kernel
theorem double18 : fast roots z18.1 z18.2 d18 k18 2 = true := by
  change pairRows.all q18 = true
  apply joinRows 40 step18_0
  apply joinRows 40 step18_1
  exact step18_2

theorem tray18 : OddFour.Cells.check roots z18.1 z18.2 d18 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table18 single18 double18
theorem pass18 : certifyFull roots z18.1 z18.2 d18 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray18,by decide +kernel⟩
theorem ready18 : readyFull (base roots) (OddTwo.Small.colour z18.1) z18.2 := wordFull lab tri pass18
def z19 : ℕ × Shade := ((recBits% 11 0x1d0150aa0d408430820540980ac4d20a2241282103205408608c0122242428718911142244408610a148280450880c81883005c0b00c016), 7)
def d19 : Data := ⟨![[(0, 1), (1, 8), (3, 0), (4, 6), (7, 5)], [(3, 2), (4, 1), (5, 4), (7, 6), (8, 8)], [(2, 6), (5, 3), (6, 1), (7, 0), (8, 4)], [(0, 8), (3, 1), (4, 4), (5, 0), (6, 3)]], ![[[18]], [[136], [144]], [[260], [96, 260]], [[17], [65], [65, 136]]]⟩
def k19 : Cache := ![(recBits% 11 0x1a594ae94d28a3145e8ad14a1d43285509a1141e832d25a2b4155aa9550a354628a510a1d431e33c4784f016c2d25a0a714d298528a494828c2e05b8b616a2d0570ad1582a8548a714c198328640bc1682c8570ac1001f83d0780881082003a0700d81a),(recBits% 11 0x34ae95529a2f45a8ad14a1942e85508a0f4196a2d2558aa54728c516a2944a8750ca14f21e33c2780b616a2d2538a694b294524a414728c5145c0b716a2b8568ab1542a4530a50d019c330640bc1742e05a0b21602b8550800fc1f03d0440841001e03a0700d019),(recBits% 11 0x695d2aa5145a8ad0da1942e84507a0d4156a2d25a2b41552a9550a394628a512a1d432853c878cf016c2d65a4a694b294524a31451702dc5b0ae15a2b0550a915029c340670cc1942f05c0b61682c8580ae1542003f07c0f41102103e0700d81a),(recBits% 11 0xd2ba554a28c516a2b4528750da1942e85509a1141e832d45a6b45682ac556aa146a8c516a2944a8850ea18f11e13c05acb516829a52ca514728c2e05b0b51682b8560ab1542a4538a60d019c328640bc16c2d0580ac1001f83e0780881082003c0740e01a)]
theorem table19 : correct roots z19.1 d19 k19 = true := by decide +kernel
theorem single19 : fast roots z19.1 z19.2 d19 k19 1 = true := by decide +kernel
def q19 := quick z19.1 z19.2 d19 k19 2
theorem step19_0 : (pairRows.take 40).all q19 = true := by decide +kernel
theorem step19_1 : ((pairRows.drop 40).take 40).all q19 = true := by decide +kernel
theorem step19_2 : ((pairRows.drop 40).drop 40).all q19 = true := by decide +kernel
theorem double19 : fast roots z19.1 z19.2 d19 k19 2 = true := by
  change pairRows.all q19 = true
  apply joinRows 40 step19_0
  apply joinRows 40 step19_1
  exact step19_2

theorem tray19 : OddFour.Cells.check roots z19.1 z19.2 d19 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table19 single19 double19
theorem pass19 : certifyFull roots z19.1 z19.2 d19 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray19,by decide +kernel⟩
theorem ready19 : readyFull (base roots) (OddTwo.Small.colour z19.1) z19.2 := wordFull lab tri pass19
def batch : Palette := [z16, z17, z18, z19]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready16
  · exact ready17
  · exact ready18
  · exact ready19
end EFL13M33Three.QuadNine.OddFive.Cells.Y1.B16


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y1.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0x1d0750aa0c228250460840880d0118822244082902a04302600849071c2248450880a41402484808c0c41802e05a0b00b015), 4)
def d20 : Data := ⟨![[(1, 8), (2, 2), (3, 1), (5, 6), (6, 7)], [(3, 8), (4, 1), (5, 7), (7, 6), (8, 2)], [(0, 1), (2, 8), (3, 6), (7, 7), (8, 0)], [(4, 7), (5, 1), (6, 5), (7, 2), (8, 3)]], ![[[66]], [], [[5], [260], [5, 144]], [[96], [96, 144]]]⟩
def k20 : Cache := ![(recBits% 11 0x1a594ae94d28a2f45a8a50ea1b42e84d08a0f41a82ad45a6b4968ad0558aad54aa851ca354628b512a2143a8650a788f09e02d65a4b414d298520a39461702d85a0ae1582ac548a714c294340670cc1902f05d0b816c2c8580ae1582a84007e0f0110210400740d819),(recBits% 11 0x1a574aa94d17a2b45286d0ca1542283d06a0ab51692d0558aa954a8e518a2d4528950ea19429e43c6784f016c2d65a8b494d29852ca514929051ca30b816e2d45a0ae15a2ac550a9150298528680ce1983205e0ba1702d0590b015c2a84007e0f81e8220420800f81e03a06c0d019),(recBits% 11 0xd2ba534a28b514a1b43285d08a0f419692d15a0ab154aa851ca3145a8a512a1d431e43c6788f09e02d65a4b414e29a530a594a292520a38b816e2d85a0ae15a2b0558aa15029c530680ce1983205e0ba1702d85a0b21602b8560800fc1e0210400780e81c),(recBits% 11 0x695d2aa534a28bd16a2b4368650aa1141a82ad45a4b45562a9550a394628b514a1d432853c6780b616b2d25a0a714b294524a414628a2e05b8b61682b8568aa1522a0538a50d019c3285d0b816c2c8580ae1581f83e07a0f01102104007c0f01d03806c0d019)]
theorem table20 : correct roots z20.1 d20 k20 = true := by decide +kernel
theorem single20 : fast roots z20.1 z20.2 d20 k20 1 = true := by decide +kernel
def q20 := quick z20.1 z20.2 d20 k20 2
theorem step20_0 : (pairRows.take 40).all q20 = true := by decide +kernel
theorem step20_1 : ((pairRows.drop 40).take 40).all q20 = true := by decide +kernel
theorem step20_2 : ((pairRows.drop 40).drop 40).all q20 = true := by decide +kernel
theorem double20 : fast roots z20.1 z20.2 d20 k20 2 = true := by
  change pairRows.all q20 = true
  apply joinRows 40 step20_0
  apply joinRows 40 step20_1
  exact step20_2

theorem tray20 : OddFour.Cells.check roots z20.1 z20.2 d20 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table20 single20 double20
theorem pass20 : certifyFull roots z20.1 z20.2 d20 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray20,by decide +kernel⟩
theorem ready20 : readyFull (base roots) (OddTwo.Small.colour z20.1) z20.2 := wordFull lab tri pass20
def z21 : ℕ × Shade := ((recBits% 11 0x1d0750611421825042033104849052022244082904a0540860890920214420831051242444808810c210288500961101882e05a0b00d017), 6)
def d21 : Data := ⟨![[(0, 2), (3, 8), (4, 4), (6, 0), (8, 7)], [(0, 0), (1, 2), (4, 5), (5, 3), (6, 7)], [(1, 3), (3, 4), (6, 8), (7, 2), (8, 1)], [(2, 0), (3, 1), (5, 2), (7, 4), (8, 3)]], ![[[257], [72, 257]], [[33], [66], [66, 129]], [[72]], [[12], [12, 129], [12, 257]]]⟩
def k21 : Cache := ![(recBits% 11 0x695d2aa5145e8b515a2943285d0aa1141969ad15a0ab155aaa550a3946a8c516a2944a8850ea18f21e13c05b0b516829c530a594a29251ca30b716c2d45a0ae15a2b0558aa1522a0538a60d019c328640bc1742d0590b01582003f07c0881081f03c0740e01b),(recBits% 11 0x69652ba554a694518a2f4568a50ea1b43284d08a0f41969ad15a0ab155aa9550a3946a8c514a2543a863c4784f016a2d25a0a694a29051ca30b616a2d0570ac1542a4530680ca1902f05d0b41642c0560800fc1f03c0440841001e03a0700d81a),(recBits% 11 0x1a574aa94517a2d4568a50da1942e84507a0ab51692d15a0ab1552a851ca3145a8950ea18f21e33c05b0b594e29a52ca494828c5145c0b716c2d45a0ad1582ac548a814e298528680ce1983285e0ba16c2c0570ac1542003e0780881082003a0700d019),(recBits% 11 0xd2ba554a28bd16a2b4368650ba0f41a82ad45a4b45682ac554aa14728c516a2943a8650a790f09e02d65a8b414e29a530a594a292520a394628a2e05b8b515c2b4550a9150298528670cc1942f05d0b816c2d0590b015c2a84007e0881001f03a0700d81a)]
theorem table21 : correct roots z21.1 d21 k21 = true := by decide +kernel
theorem single21 : fast roots z21.1 z21.2 d21 k21 1 = true := by decide +kernel
def q21 := quick z21.1 z21.2 d21 k21 2
theorem step21_0 : (pairRows.take 40).all q21 = true := by decide +kernel
theorem step21_1 : ((pairRows.drop 40).take 40).all q21 = true := by decide +kernel
theorem step21_2 : ((pairRows.drop 40).drop 40).all q21 = true := by decide +kernel
theorem double21 : fast roots z21.1 z21.2 d21 k21 2 = true := by
  change pairRows.all q21 = true
  apply joinRows 40 step21_0
  apply joinRows 40 step21_1
  exact step21_2

theorem tray21 : OddFour.Cells.check roots z21.1 z21.2 d21 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table21 single21 double21
theorem pass21 : certifyFull roots z21.1 z21.2 d21 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray21,by decide +kernel⟩
theorem ready21 : readyFull (base roots) (OddTwo.Small.colour z21.1) z21.2 := wordFull lab tri pass21
def z22 : ℕ × Shade := ((recBits% 11 0x1d03506a04128230420440762090920a404448250420640a60c9112121438870092122218290490880c41702d05806c0b014), 0)
def d22 : Data := ⟨![[(1, 5), (2, 3), (3, 8), (4, 6), (8, 4)], [(0, 2), (3, 3), (5, 7), (7, 5), (8, 6)], [(0, 3), (5, 1), (6, 7), (7, 8), (8, 5)], [(1, 6), (3, 1), (4, 8), (5, 3), (6, 5)]], ![[[6], [20]], [[129]], [[96], [257], [5, 96]], [[72], [96], [96, 258]]]⟩
def k22 : Cache := ![(recBits% 11 0xd2ba534a28bd16a294368650ba1141a82ad45a4b45682ab552aa14728d518a2543a8650a790f19e13c05b0b496829a530a594929051ca31451702d85a0ae15a2b0558a814e298528660c81782e05b0b215c2b0550800fc1e0220420740e01b),(recBits% 11 0x695d2aa5145e8ad14a1b43285d0aa1141e832d45a2b41562aa550a394628a50ea18f21e33c2780b596a2d0538a694c296528a494828e5185b8b51682b8568ab1542a4540a60d019c330650c81782e85c0b61642c0570ac1001f83e0440841001f03c0740d81a),(recBits% 11 0x695d2aa534a28bd15a294368650aa0f4196a2d15a0ab1552a9550a394628b512a1d431e43c05b0b59692d0538a694b294524a41461702dc5b0b415c2b4560aa1522a0538680ce198328640bc1742e05b0b41642c0570800fc1f03d0780881001f03c0700d81a),(recBits% 11 0xd2ca574aa94518a2f45a8ad14a1d43686509a1141a82ad45a6b45682ac556aa95428e518a2d44a8850ea18f09e02d65a8a694c296520a394628a2e05b0b515c2b0558a914e298528680ce1943205e0ba16c2c8580aa1001f83e0780881081f03806c0d019)]
theorem table22 : correct roots z22.1 d22 k22 = true := by decide +kernel
theorem single22 : fast roots z22.1 z22.2 d22 k22 1 = true := by decide +kernel
def q22 := quick z22.1 z22.2 d22 k22 2
theorem step22_0 : (pairRows.take 40).all q22 = true := by decide +kernel
theorem step22_1 : ((pairRows.drop 40).take 40).all q22 = true := by decide +kernel
theorem step22_2 : ((pairRows.drop 40).drop 40).all q22 = true := by decide +kernel
theorem double22 : fast roots z22.1 z22.2 d22 k22 2 = true := by
  change pairRows.all q22 = true
  apply joinRows 40 step22_0
  apply joinRows 40 step22_1
  exact step22_2

theorem tray22 : OddFour.Cells.check roots z22.1 z22.2 d22 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table22 single22 double22
theorem pass22 : certifyFull roots z22.1 z22.2 d22 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray22,by decide +kernel⟩
theorem ready22 : readyFull (base roots) (OddTwo.Small.colour z22.1) z22.2 := wordFull lab tri pass22
def z23 : ℕ × Shade := ((recBits% 11 0x741541a8108e094118150220231262090110a07304604851051c43847008810a210298490620c01702d0340640c016), 3)
def d23 : Data := ⟨![[(0, 7), (1, 8), (3, 5), (4, 4), (6, 1)], [(0, 5), (3, 1), (4, 6), (5, 8), (6, 7)], [(4, 5), (5, 2), (6, 8), (7, 6), (8, 7)], [(2, 1), (3, 4), (5, 5), (7, 7), (8, 0)]], ![[[66]], [[96], [96, 257]], [[96], [96, 258]], [[36], [36, 136]]]⟩
def k23 : Cache := ![(recBits% 11 0x34b295d28a3145e8b515a2943a86d0aa1141e832d25a2b41562ab552aa14728d518a2944a8850e78cf11e13c05acb4968298528a414728c2e05b8b616a2d0568ac1542a4540a714c1a0330640bc1702d0590ae1582003f07a0f0110210400740d81a),(recBits% 11 0xd2ca554a28c517a2b4528750da1942e84d08a0eb5169ad0558aad552a851ca354628b514a2543a863c2780b596a2d0534a614b294520a39461702d85a8b415c2b0550a914e298340650c81782e85b0b41642c0560800fc1f03c0420800f81e03a0700d81a),(recBits% 11 0x34ae94d28a2d4568a50da1942e84507a0d4156a2d25a2ab1552a851ca3145a8a512a19429e43c05b0b59692d0538a694b294524a41451702dc5b0b415c2b4560aa1522a0538a50d019c3285e0ba1702c8580ae1582003f07c0f41e02104007c0f01d03806c0d019),(recBits% 11 0x1a574aa94517a2d45686d0ba1542283d065a8b4968aac554aa14628b514a2543a8650a790f19e13c05acb516829c534a614a292520a394628a2dc5a8ae15a2ac548a814c294340670cc1942f05d0b816c2d0580ae1582a84007e0f81102003e0740e01b)]
theorem table23 : correct roots z23.1 d23 k23 = true := by decide +kernel
theorem single23 : fast roots z23.1 z23.2 d23 k23 1 = true := by decide +kernel
def q23 := quick z23.1 z23.2 d23 k23 2
theorem step23_0 : (pairRows.take 40).all q23 = true := by decide +kernel
theorem step23_1 : ((pairRows.drop 40).take 40).all q23 = true := by decide +kernel
theorem step23_2 : ((pairRows.drop 40).drop 40).all q23 = true := by decide +kernel
theorem double23 : fast roots z23.1 z23.2 d23 k23 2 = true := by
  change pairRows.all q23 = true
  apply joinRows 40 step23_0
  apply joinRows 40 step23_1
  exact step23_2

theorem tray23 : OddFour.Cells.check roots z23.1 z23.2 d23 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table23 single23 double23
theorem pass23 : certifyFull roots z23.1 z23.2 d23 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray23,by decide +kernel⟩
theorem ready23 : readyFull (base roots) (OddTwo.Small.colour z23.1) z23.2 := wordFull lab tri pass23
def batch : Palette := [z20, z21, z22, z23]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready20
  · exact ready21
  · exact ready22
  · exact ready23
end EFL13M33Three.QuadNine.OddFive.Cells.Y1.B20


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y1.B24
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

def z24 : ℕ × Shade := ((recBits% 11 0xe80a8350210c1282304203405624c41212414128210320540848c8510920a388708e012422844087096118220320620b80c814), 2)
def d24 : Data := ⟨![[(1, 7), (4, 4), (5, 3), (6, 1), (7, 8)], [(0, 0), (3, 5), (4, 1), (6, 7), (8, 4)], [(2, 3), (3, 1), (5, 6), (7, 4), (8, 8)], [(1, 1), (2, 8), (3, 3), (6, 4), (8, 5)]], ![[[18], [130], [18, 96]], [[17], [17, 260]], [[12], [36], [36, 72]], [[72], [34, 72], [72, 258]]]⟩
def k24 : Cache := ![(recBits% 11 0x34b295d2aa534a28c517a2d4568750da1942e84d08a0f41a82ad35a4b4155aaa552aa146a8b510a1d431e43c2780b51692d0538a614b29251ca31451702dc5a0ae15a2ac540a614a1a0338660c81742e0590b015c2a84007e0f81e83c0440841001f03a06c0d019),(recBits% 11 0xd2ba554a28b515a294368650ba1141e832d45a6b45682ac556aa94728d518a2d4528950ea18f21e23c25b0b516829c530a594a29251ca30b716c2d45a0ae15a2b0550a915029c530680ce1942f05d0b61682c8580800fc1f03c0440841001f03c0740e01a),(recBits% 11 0xd2ba554a28bd16a2b4368650ba15422835055a8b45682ac554aa14728c516a2543a8650a790f19e13c05acb516829c534a594a292520a394628a2e05a8ae15a2ac550a814c294340670cc1942e85c0b61682c8580ae1582a84007e0881082003e0740e01b),(recBits% 11 0xd2ba534a28bd16a294368650ba1141e835055a8b4d692d15a0ab155aa9550a3946a8b512a2143a8650a790f11e13c05b0b414e29852ca494728c5145c0b61682b4560ab1522a0538a50d019c330640bc1742e0580ae1582a84007e0f0110210400740e01b)]
theorem table24 : correct roots z24.1 d24 k24 = true := by decide +kernel
theorem single24 : fast roots z24.1 z24.2 d24 k24 1 = true := by decide +kernel
def q24 := quick z24.1 z24.2 d24 k24 2
theorem step24_0 : (pairRows.take 40).all q24 = true := by decide +kernel
theorem step24_1 : ((pairRows.drop 40).take 40).all q24 = true := by decide +kernel
theorem step24_2 : ((pairRows.drop 40).drop 40).all q24 = true := by decide +kernel
theorem double24 : fast roots z24.1 z24.2 d24 k24 2 = true := by
  change pairRows.all q24 = true
  apply joinRows 40 step24_0
  apply joinRows 40 step24_1
  exact step24_2

theorem tray24 : OddFour.Cells.check roots z24.1 z24.2 d24 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table24 single24 double24
theorem pass24 : certifyFull roots z24.1 z24.2 d24 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray24,by decide +kernel⟩
theorem ready24 : readyFull (base roots) (OddTwo.Small.colour z24.1) z24.2 := wordFull lab tri pass24
def z25 : ℕ × Shade := ((recBits% 11 0xd4084504a08c0a81302202c04622c412124148088d0520840c608c09802444808510620a38870891112220420520a011c1802d0360580a814), 5)
def d25 : Data := ⟨![[(1, 1), (3, 3), (4, 2), (5, 8), (6, 0)], [(1, 6), (3, 0), (5, 4), (7, 1), (8, 2)], [(0, 0), (2, 4), (4, 3), (6, 8), (7, 2)], [(2, 0), (3, 7), (4, 4), (6, 2), (7, 6)]], ![[[18], [34], [18, 136]], [[264]], [[17], [129], [17, 36]], [[144], [36, 144]]]⟩
def k25 : Cache := ![(recBits% 11 0x69652ba554a28c517a2d4568a50ea1b43285d09a1141e82ad45a6b45682ac554aa14728d518a2d44a8850ea19429e23c2780b596a2d0534a614b29051ca31451702d45a0ae1582a4538a60d019c328640ba16c2c8560aa1001f83e0440800f81d03806c0d019),(recBits% 11 0x695d28a2f45a8ad0da1942e84507a0d4156a2d25a2b41562aa550a394628b512a19429e43c6784f016c2d65a8b414e29a52ca494828e5185b8b51682b8568ab152298528680ce198328640bc1742e0590b015c2b0550800f81e0220420800f81d03806c0d019),(recBits% 11 0x34b295d2aa514628bd16a2943a86d0ca1742a84d08a0cb4d68ad0554aa55428d518a2d4528850e790f11e13c05b0b51692d0538a614a29251ca30b716c2d0570ad1562a8548a814e298340670c81782e85b0b21582003f07c0f01102003c0740e01b),(recBits% 11 0x1a594ae94517a2d4568750da1942a84d08a0f41a82ad35a0aad552a851aa3145a8a510a19429e43c4780b616a2d0538a594a28e518a28b816c2d4570ad1582ac550a915029c530a50d019c3285e0ba16c2c8580ac1542003f07c0881082003e0740e01b)]
theorem table25 : correct roots z25.1 d25 k25 = true := by decide +kernel
theorem single25 : fast roots z25.1 z25.2 d25 k25 1 = true := by decide +kernel
def q25 := quick z25.1 z25.2 d25 k25 2
theorem step25_0 : (pairRows.take 40).all q25 = true := by decide +kernel
theorem step25_1 : ((pairRows.drop 40).take 40).all q25 = true := by decide +kernel
theorem step25_2 : ((pairRows.drop 40).drop 40).all q25 = true := by decide +kernel
theorem double25 : fast roots z25.1 z25.2 d25 k25 2 = true := by
  change pairRows.all q25 = true
  apply joinRows 40 step25_0
  apply joinRows 40 step25_1
  exact step25_2

theorem tray25 : OddFour.Cells.check roots z25.1 z25.2 d25 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table25 single25 double25
theorem pass25 : certifyFull roots z25.1 z25.2 d25 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray25,by decide +kernel⟩
theorem ready25 : readyFull (base roots) (OddTwo.Small.colour z25.1) z25.2 := wordFull lab tri pass25
def batch : Palette := [z24, z25]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ready24
  · exact ready25
end EFL13M33Three.QuadNine.OddFive.Cells.Y1.B24
