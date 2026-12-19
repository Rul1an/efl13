module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B16
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [56, 196, 266, 336, 416]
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

def z16 : ℕ × Shade := ((recBits% 11 0x741680a830aa14c0662490520223414825042053004248410620a410710e11c02444808b10c2142804a0900c8180250480640b80c), 5)
def d16 : Data := ⟨![[(1, 0), (3, 4), (4, 6), (5, 2), (8, 1)], [(1, 4), (2, 7), (3, 1), (7, 6), (8, 8)], [(4, 8), (5, 4), (6, 6), (7, 1), (8, 7)], [(2, 6), (4, 4), (5, 0), (6, 8), (8, 3)]], ![[], [[130], [136], [6, 136]], [[96]], [[36], [260]]]⟩
def k16 : Cache := ![(recBits% 11 0x345e8b515a1141e82ad45a6b45682ac556aa95428e51aa3145a8950ea19429e23c2780b616b2d4538a694c296524a414728c5145c0b616a2d0570ac1562a4530a50ce1943205e0ba16c2c8580ac1001f83e0780c41802f05a0881001f03a0700d81a03204808810),(recBits% 11 0xd17a2d45284507a0cb51692d15a0aa55428e518a2543a8650a790f19e13c05b0b59692d0538a694c296524a414728a2e05b8b61682b4560ab15229c530a50d019c3205e0ba1702d8590b015c2b0550800fc1e0310600b8168220420800e01b03204c09010),(recBits% 11 0xd17a2d4568a508a0f4156a2d25a2ab1552a9518a2d4528950ea19429e43c05b0b59692d0538a694b294520a31451702dc5b0b415c2b4560a9150294340660ca1782e85c0b61642c0570ac1001f83e07a0f01883005e0b8168220420800f81e03a0700d81a0260440800f),(recBits% 11 0xd17a2b42283d055a6b49682ac554aa55428e51aa3145a8a512a2143a8650a790f09e02d85a4b414c296528a494728c5145b8b515c2ac550a9150298340670cc1782e85c0b41642c0550800fc1f03d0600bc1702d0440841001f03a06c0d0130240440800f)]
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
def z17 : ℕ × Shade := ((recBits% 11 0x740d42a8350214c28820c492124041482504205408608c0920216418820e31222404408610a210290510880c41301a03005c0700d), 1)
def d17 : Data := ⟨![[(1, 4), (3, 5), (4, 2), (5, 0), (6, 3)], [(3, 7), (4, 3), (5, 5), (6, 2), (8, 6)], [(0, 2), (2, 7), (6, 0), (7, 8), (8, 4)], [(1, 2), (2, 0), (3, 6), (5, 4), (8, 8)]], ![[[18], [18, 65]], [[96]], [[5], [257], [130, 257]], [[12]]]⟩
def k17 : Cache := ![(recBits% 11 0xd18a2f45a8ad14a1341e835055a8b4d682ac554aa14728d518a2d4428750ca14f11e13c05acb516829a530a594828e5145b0b51682b8560ab15229c530a50d019c328640bc16c2c8580ac1542003f0780c41802f0440841001d03806c0d01902604808810),(recBits% 11 0x1a2f45a8ad14a1141e835055a8b4d682ac556aa954a8e51aa3145a89510a1d429e13c05b0b516929c530a594a292518a28b816e2d0570ad1562a8548a814c19c330640bc1742e05a0b21602b8550800f81e8310600bc1702204207c0f01d03806c0d0190240440800f),(recBits% 11 0x1a2f45a8a508a0cb51692d15a0ab154aa851ca314528950ea18f21e33c2780b616b2d25a0a714b294524a41461702dc5b0b415c2b4560ab1542a4540a70d019c330640bc1742d85a0b21602b8560800fc1f03005e0b8110210400780e81b02604808810),(recBits% 11 0xd17a2d45284507a0ab5169ad25a2b41562ab550a3946a8c516a254428750ca14f21e13c05b0b59692d0534a614b292520a394628a2e05b0b415c2b0558a914e298528680ce1902f05d0b81642c0570ac1542003f0620b8168220420800e01b03204c09010)]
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
def z18 : ℕ × Shade := ((recBits% 11 0x1a85506a042982701a02b124828891020a412821039813004889090a21041071892122220430840a4140250450880c0130250480640c015), 2)
def d18 : Data := ⟨![[(1, 8), (3, 0), (4, 6), (5, 7), (8, 1)], [(2, 7), (3, 4), (4, 0), (7, 6), (8, 5)], [(1, 6), (5, 4), (6, 0), (7, 1), (8, 3)], [(2, 0), (4, 1), (6, 8), (7, 3), (8, 4)]], ![[[34], [34, 72]], [[20], [136], [20, 72]], [[34], [96], [96, 130]], [[260], [17, 260]]]⟩
def k18 : Cache := ![(recBits% 11 0x68bd16a2b422835055a8b4d68ad0558aad552a851ca3145a89510a1d431e43c4784f016c2d65a0a714d29852ca414728c5145c0b51682b0558a914e298528680ce1943205e0ba16c2c8580ac1541f83e0780c41782d0440841001f03a0700d81a03204c09011),(recBits% 11 0x68bd16a2b41e835055a8b45682aa550a394628b512a1d432853c878cf11e13c05b0b516829a530a594a292520a394628a2e05b0b515c2b4560ab1542a0538a614a19c3285e0ba1682c8580ac1542003f07c0c41802f0440841001f03a0700d81a0260480800f),(recBits% 11 0x68bd16a2b45284507a0cb51692d15a0ab1552a9550a394628b512a1d432853c6780b616b2d2538a694b292518a28b816e2d8570ac1522a0538a50d019c330650c81782e85c0b015c2b0550800f81e83c0620c01782e05a0841001f03a0700d81a03204c09010),(recBits% 11 0x345e8ad08a0f41a82ad45a4b41562aa552aa14728c516a2944a8650a790f09e02d85acb496829c534a594a292520a28b816e2d85a8ae15a2b0550a915029c530a50d019c3305d0b81682c8570aa1001f83e0620c01782e05a0881001f03a0700d81a02604808810)]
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
def z19 : ℕ × Shade := ((recBits% 11 0x1a85506a042985104a08c056249092022041681902a04302600919092083844808a112218288500901182283206005c0700c), 1)
def d19 : Data := ⟨![[(3, 7), (5, 8), (6, 6), (7, 3), (8, 4)], [(2, 2), (3, 6), (4, 4), (5, 5), (6, 0)], [(1, 7), (3, 4), (4, 8), (7, 6), (8, 5)], [(1, 4), (2, 7), (4, 0), (6, 5), (8, 8)]], ![[[72], [96]], [[12]], [[130], [144], [12, 130]], [[6], [6, 72]]]⟩
def k19 : Cache := ![(recBits% 11 0xd17a2b45284507a0d4156a2d25a2b41562aa552a394628a512a1d431e43c05b0b594e29a52ca5149290518a28b816e2d85a0ae15a2a8540a714a1a0330650c81782e85c0b61682c8580ac1542003f07c0f41883005e0b81102104007c0f01d03806c0c8130240440800f),(recBits% 11 0x1a3145e8b509a1141e832d45a2b41562ab554aa14728d518a2d45289510a1d432853c4784f016b2d45a0a694c296520a394628a2e05b0b515c2b0550a914c294340670ca1782e85b0b41642c0550800f81802f05a0841001f03a0700d81a0260440800f),(recBits% 11 0x68b515a2942283d06a0ab45682ac554aa14728b512a1d431e43c6788f09e02d85acb414e29a530a594929051ca31451702dc5b0b51682b8560ab1522a0538a50d019c328640bc1742d8590ac1541f83e0780c41802f05a0881082003e0740e01a03204808810),(recBits% 11 0xd17a2d45284507a0d4156a2d15a0ab155aaa552aa146a8c516a254428750a790f11e13c05a8b496829c530a594928e518a28b816e2d85a0ae15a2b0558a915029c530680ce1902f05d0b61642c0560aa1001f03c0620c01702d0440840e01b03204c08810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B16


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B20
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [56, 196, 266, 336, 416]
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

def z20 : ℕ × Shade := ((recBits% 11 0x1d05a0740542a810aa08c1080890920a21440821032043026009190a212420831051c02484888910c1442484808e0c8180250360580a814), 3)
def d20 : Data := ⟨![[(2, 4), (3, 7), (4, 0), (6, 2), (8, 6)], [(2, 1), (5, 5), (6, 4), (7, 2), (8, 0)], [(3, 6), (4, 7), (5, 0), (7, 8), (8, 2)], [(1, 6), (3, 0), (4, 4), (5, 8), (6, 1)]], ![[[20]], [], [[144], [34, 144]], [[72], [72, 144]]]⟩
def k20 : Cache := ![(recBits% 11 0x345e8b515a1141e835055a6b45682ac556aa95428e51aa3145a8a512a2143a8650a790f11e13c05b0b516829c530a514728c5145b8b616a2b8560ab1542a4540a714c1a03285e0ba16c2d0590b01582a84007e0f81882f05a0881082003e0740e01b0260480800f),(recBits% 11 0x1a2f45a8ad08a0f4196a2d25a2b41562aa552aa14728c516a2543a853c878cf016c2d65a4b414e29a52ca5149290518a28b816e2d8570ac1542a4540a50d01983285e0ba1702d85a0b21602b8560aa1001f83e0620bc1702d0440841001f03a0700d81a0240440800f),(recBits% 11 0x345e8b515a2942283d06a0ab51692ac554aa54728c516a2944a8750ca14f21e33c2780b616a2d2538a694c294524a414728c2e05b8b515a2ac550a9150298528670cc1902f05d0b81682c8570aa1001f83e07a0c01782e0440800f81e03a0700d8190260480800f),(recBits% 11 0xd18a2f45a8ad14a1141e835055a8b4d68aac556aa95428d518a2d44a8850ea19429e23c2780b516829a530a594828e5185c0b616a2b8560ab152298528680ce1943205e0ba16c2c8560aa1001f83e0780c41802f05a0881001f03a0700d81a03204c09011)]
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
def z21 : ℕ × Shade := ((recBits% 11 0x6a154085704a08c1080cc458824248288910a2041281cc010a20c414820e2126228448850a2128248480880c8188250480600b014), 7)
def d21 : Data := ⟨![[(2, 4), (3, 1), (4, 3), (5, 5), (6, 6)], [(0, 6), (3, 5), (4, 0), (7, 4), (8, 2)], [(1, 5), (3, 2), (4, 8), (7, 1), (8, 6)], [(2, 0), (5, 3), (6, 8), (7, 5), (8, 1)]], ![[[12], [96], [20, 96]], [[144], [257], [72, 257]], [[130], [144]], [[36], [96], [5, 96]]]⟩
def k21 : Cache := ![(recBits% 11 0xd18a2f45a8ad09a1141e832d35a2b41562ab554aa14728d518a2d45289510a1d432853c4780b596a2d0534a614b29051ca31451702d85a8ac1562a8548a714c294340670ca1782e85b0b41642c05507e0f81883005a0881082003a06c0d0130240440800f),(recBits% 11 0x1a2f45a8ad14a0f4196a2d1558aa95428c516a2944a8750c790f19e23c2780b616b2d0538a614b294524a414728c2e05b8b616a2d0570ad1582ac540a714c19c328640bc1742d85a0b21602b04007e0f81883005e0881082003e0780e81c03604c09010),(recBits% 11 0xd17a2d4568a508a0f41a82ad15a0ab1552a851ca3144a8650a790f11e13c05b0b596a2d0538a694c296524a414728c5145c0b716a2d0568ac1562a4540a714a1a0338640bc1742d8590ac1541f83e0780c41802f05a0881001f03a0700d81a02604808810),(recBits% 11 0x1a2f45a8ad08a0f41a82ad45a4b45682ac554aa55428e518a2d4528950ca14f19e02d85acb494e29a52ca5149290518a28b816e2b8568ac1542a4540a714a1a0338660ca1782e85c0b61682c0570ac1542003f07c0f41883005e0b41082003e0740d81a02604808810)]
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
def z22 : ℕ × Shade := ((recBits% 11 0x35021542882504602b1348490520221410818c0980244484901062083884909112022c43085094124228440620c0138190280380680c), 7)
def d22 : Data := ⟨![[(2, 4), (4, 5), (5, 2), (6, 6), (8, 8)], [(3, 1), (4, 8), (5, 5), (7, 3), (8, 4)], [(1, 4), (3, 0), (4, 2), (7, 6), (8, 3)], [(0, 0), (2, 5), (3, 6), (5, 1), (6, 4)]], ![[[260]], [], [[18], [136], [12, 18]], [[5], [33], [65]]]⟩
def k22 : Cache := ![(recBits% 11 0x345a8ad08a0d4156a2d35a4b41562ab552aa14728d518a2d45289510a1d431e43c2780b616a2d25a0a714c296528a494728a2e05b8b515a2ac550a914c294340670cc1782e05a0b21602b8550800fc1f03d0600bc1702d0440840f81d03806c0d0130240440800f),(recBits% 11 0x68bd16a2b45284507a0d4156a2d25a0ab1552a951ca3145a8750ca14f21e13c05b0b596a2d2538a694c296528a494828c5145c0b716a2d0570ad1542a4540a614a1a0338660c81782e85c0b41642b8550800f81e8310600bc1102104007c0f01d03806c0d0130240440800f),(recBits% 11 0xd16a2b45284506a0ab5168ad0558aa14728c516a2543a863c6788f09e02d85acb516829c534a614929051ca31451702dc5b0b51682b8568ac1562a4538a614a1a0338640bc16c2c0560aa0fc1f03c0620c01782d0440840f81d03806c0d01902604808810),(recBits% 11 0x68c517a2942684507a0cb5169ad25a2b41562ab552aa14728c516a294428750c788f09e02d65a4b414d29852ca41471702d85a0ae1582ac550a914c1a0338660bc1742d85a0b21602b8560800fc1e0310600b8110210400780e81b02604808810)]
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
def z23 : ℕ × Shade := ((recBits% 11 0x7405418550a60941080d0160231248290111a0530460484106208388700921222404488810e14c250490900c4180240320580a80e), 2)
def d23 : Data := ⟨![[(2, 1), (5, 4), (6, 3), (7, 7), (8, 8)], [(2, 0), (3, 4), (4, 1), (6, 7), (7, 6)], [(0, 3), (1, 5), (4, 6), (6, 8), (8, 0)], [(1, 8), (3, 7), (4, 4), (5, 0), (8, 3)]], ![[[36]], [[72], [72, 144]], [[17], [65], [17, 66]], [[18], [34]]]⟩
def k23 : Cache := ![(recBits% 11 0xd17a2d45683d06a0ab5168ad0554aa55428e518a2d4528950ea19429e43c6780b616b2d25a0a714d296524a414628a2e05b0ae15a2a8540a714a19c330650bc1702d85a0b21602b8560aa1001f83d0620c01782e0440841001f03a0700d81a0260480880f),(recBits% 11 0x1a3145e8b515a1341e835055a6b45682ab554aa146a8c516a2143a8650a788f09e02d85a8a714b294524a394628a2e05b0b515c2b4560ab1542a4540a714c294340670ca1782d85a0b21602b04007e0f81883005a0881082003e0700d81a0260480880f),(recBits% 11 0x1a2f45a8a508a0f4196a2d35a2ab1552a9550a354628a512a2143a863c8784f016a2d25a0a714c294524a38b816e2d85a8b415c2b4560a914e298340650c81782e85a0b01582003f07c0f41883005e0b8110210400780e81c03404c09011),(recBits% 11 0x1a2f45a8ad14a1141e82ad35a2b41562ab554a394628b512a2143a8650a790f11e13c05b0b516829c534a614b292520a394628a2e05b0b41582ac548a714c1a0338650bc1742c8560aa0fc1f03c0620c01782d0440841001f03a0700d81a03204c09010)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B20


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B24
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [56, 196, 266, 336, 416]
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

def z24 : ℕ × Shade := ((recBits% 11 0xe82d03506a042a82090d10209410814c19222404288490820c388708e0124224420510901182203304c0940d01802c0540a00f), 1)
def d24 : Data := ⟨![[(1, 0), (3, 2), (5, 3), (7, 4), (8, 5)], [(0, 3), (4, 4), (6, 6), (7, 5), (8, 2)], [(2, 6), (3, 3), (5, 0), (6, 2), (8, 7)], [(1, 6), (4, 0), (5, 5), (7, 7), (8, 8)]], ![[[34], [130], [72, 130]], [[17], [65], [129]], [], [[144], [6, 144], [34, 144]]]⟩
def k24 : Cache := ![(recBits% 11 0x345e8b515a2942283d065a8b4968ad0558aa95428e516a2543a853c878cf09e02d65a8b414e29a530a594928e518a28b816a2d0570ad1522a0530a50d019c330640bc1742e05b0b015c2b0550800fc1f03c0620c01782d0420800f81d03806c0d01902604808810),(recBits% 11 0xd17a2d4568a508a0f4196a2d25a0ab1552a9550a394628b50ea18f21e33c2780b61692d0538a694b294524a40b816e2d85a0ad1582ac550a915029c530670cc1902f05d0b81682c8570800fc1f03d0780c41802e0440800f81e03a0700d81a02604808810),(recBits% 11 0xd17a2d45684506a0ab5169ad25a2b41562ab554aa14728d518a2944a8750ca14f21e13c05b0b516829852ca514928e518a28b816e2d4570ab1542a4540a614a1a0330650bc1742e05b0b41642c0570ac1542003f07c0c41802f0440841001f03806c0d0130240440800f),(recBits% 11 0x68bd16a2b45284507a0ab49682ac554aa55428e518a2d44a8750ca14f19e13c05b0b59692d0538a614b292520a394628a2e05b8b51682b8568ab1522a0530a50d019c330640bc1742e0590b01541f83e07a0f01883005e0b81102103e0740d81a03204808810)]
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
def z25 : ℕ × Shade := ((recBits% 11 0xe83a810a61440680ac492124044082502a042444849010b20a38449091120228448861081482884a0921202383304c0680c014), 8)
def d25 : Data := ⟨![[(1, 1), (4, 3), (5, 4), (7, 7), (8, 2)], [(3, 0), (4, 4), (5, 3), (7, 6), (8, 5)], [(0, 7), (4, 0), (5, 1), (6, 3), (8, 4)], [(1, 4), (3, 5), (6, 6), (7, 0), (8, 7)]], ![[[18], [130]], [[144], [96, 144]], [[96], [9, 96], [96, 257]], [[72], [3, 72], [72, 130]]]⟩
def k25 : Cache := ![(recBits% 11 0x1a2f45a8ad14a1141e835055a8b49682ac554aa54628b512a1d429e43c6784f016c2d45a4b414e29a530a594828e518a28b816a2d0570ad1562a4540a614a1a0338660c81782e0590b015c2a84007e0f81e83c0620c01702d0440841001f03a0700d81a02604808810),(recBits% 11 0x1a2f45a8ad07a0d415692d0558aa954a8e518a2d4528950ca14f21e33c25b0b596a2d2538a694c296528a494828e518a28b816e2d45a0ae1562a8540a614a1a0330640bc1742e05a0b21602b8550800fc1f03d0620c01782104007c0f01d03806c0d01902604808810),(recBits% 11 0xd17a2d45284507a0cb5169ad25a0ab155aa9550a3946a8c516a2944a8750c790f016c2d45a4a714c296528a494728c2e05b8b515c2b4558aa1522a0530680ce1983205e0ba1702c8580ae1001f83e07a0f01802f05c0881082003e0780e81c03404c09011),(recBits% 11 0x1a2d4568a508a0d4156a2d25a0ab1552a851ca3145a8950ea19429e43c2780b596829c534a5949290518a28b716c2d45a0ae15a2ac548a814e294340670ca1902e85c0b61642c0570ac1542003f07c0f01883005e0881082003a0700d81a03204c08810)]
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
def z26 : ℕ × Shade := ((recBits% 11 0x1d05a07405408550a609406808c4521a22440828c1181216414820e11c024848085094120230330480640c01602a0380680c), 3)
def d26 : Data := ⟨![[(1, 2), (4, 7), (5, 1), (7, 6), (8, 0)], [(3, 2), (5, 4), (6, 5), (7, 1), (8, 8)], [(2, 1), (3, 4), (4, 2), (5, 8), (6, 7)], [(1, 1), (2, 7), (4, 6), (6, 4), (8, 2)]], ![[[34], [34, 144]], [[136], [136, 260]], [[12]], [[260], [18, 260]]]⟩
def k26 : Cache := ![(recBits% 11 0x1a2f45a8ad14a1141e835055a8b49682ac554aa55428e518a2d43a8650a790f09e02d65a8b496829c534a614b292520a394628a2e05b8b51682b4558a9150298338660c81782e85c0b21602b8550800fc1f03d0780c41802e05a0881082003e0740d81a03204c09011),(recBits% 11 0x345e8b514a1141a82ad25a2b41562a951ca314528950ea19429e43c6780b616b2d2534a594a292520a31451702dc5a0ae15a2b0550a915029c340670cc1943205e0ba16c2d0590b015c2a83f07c0f41882f05c0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0x68c517a2d42684507a0d4156a2d15a0ab155aaa550a3946a8c514a254428750ca14f11e13c05acb516829852ca514828e518a28b816c2d4570ac1562a8548a614a1a0338650bc1742d85a0b21602a84007c0c41802f0440841001f03a0700d81a0240440800f),(recBits% 11 0x345a8a508a0f41a82ad45a6b45682ac556aa954aa851ca3145a89510a1d432853c8784f016c2d45a4b414e29852ca494728c5145c0b716c2d0570ad1582ac540a714c294340670c81782e85b0b21582a84007e0f81e0310600bc170220420800e81c03204c09011)]
theorem table26 : correct roots z26.1 d26 k26 = true := by decide +kernel
theorem single26 : fast roots z26.1 z26.2 d26 k26 1 = true := by decide +kernel
def q26 := quick z26.1 z26.2 d26 k26 2
theorem step26_0 : (pairRows.take 40).all q26 = true := by decide +kernel
theorem step26_1 : ((pairRows.drop 40).take 40).all q26 = true := by decide +kernel
theorem step26_2 : ((pairRows.drop 40).drop 40).all q26 = true := by decide +kernel
theorem double26 : fast roots z26.1 z26.2 d26 k26 2 = true := by
  change pairRows.all q26 = true
  apply joinRows 40 step26_0
  apply joinRows 40 step26_1
  exact step26_2

theorem tray26 : OddFour.Cells.check roots z26.1 z26.2 d26 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table26 single26 double26
theorem pass26 : certifyFull roots z26.1 z26.2 d26 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray26,by decide +kernel⟩
theorem ready26 : readyFull (base roots) (OddTwo.Small.colour z26.1) z26.2 := wordFull lab tri pass26
def z27 : ℕ × Shade := ((recBits% 11 0x3a0aa0d408550a602b1348490110a0840c81502120214418820e21c23804808a1102144205108c114190300320600b00f), 4)
def d27 : Data := ⟨![[(2, 6), (3, 3), (4, 8), (6, 7), (8, 1)], [(2, 7), (4, 1), (5, 2), (6, 6), (8, 8)], [(0, 1), (1, 2), (3, 8), (5, 6), (8, 7)], [(1, 7), (5, 8), (6, 2), (7, 3), (8, 5)]], ![[[72], [17, 72], [20, 72]], [[20], [36]], [[3], [257]], [[34], [34, 136]]]⟩
def k27 : Cache := ![(recBits% 11 0xd17a2d45684507a0d4156a2d35a2b41562ab554aa146a8c516a2944a8750ca14f21e23c2780b516829c530a594a29251ca314516e2d85a8ae15a2b0558aa1522a0538a50d019c3285e0ba16c2d0590b01582003f07c0c41802f05a0881082003a0700d81a0260480800f),(recBits% 11 0x1a2f45a8ad08a0d4156a2d35a4b41562ab552aa14728d518a2944a8850ea18f21e13c05b0b516829c530a594a29251ca31451702dc570ad1562a8548a814c294340670bc1742e05a0b215c2a84007e0f81e8310600bc1702d0440841001f03a0700d81a0240440800f),(recBits% 11 0x1a2f45a8ad14a1141d6a2d35a4b45682ac556aa14728d518a2143a863c8788f09e02d85acb494e29a530a514929051ca30b816c2d4570ac1542a4538a60d019c330640bc1742e05a0b215c2b04007e0f41e0310600b8110210400780e81c03606809812),(recBits% 11 0x68bd16a2b45284506a0ab4968ad0558aa55428e518a2d44a8750c790f19e02d85acb496829c534a594828c5145c0b716c2d0568ac15229c528680ce1943205e0ba1702d8590b015c2b05507e0f81e83c0620c01782e05a0881001f03a0700d81a03204c09011)]
theorem table27 : correct roots z27.1 d27 k27 = true := by decide +kernel
theorem single27 : fast roots z27.1 z27.2 d27 k27 1 = true := by decide +kernel
def q27 := quick z27.1 z27.2 d27 k27 2
theorem step27_0 : (pairRows.take 40).all q27 = true := by decide +kernel
theorem step27_1 : ((pairRows.drop 40).take 40).all q27 = true := by decide +kernel
theorem step27_2 : ((pairRows.drop 40).drop 40).all q27 = true := by decide +kernel
theorem double27 : fast roots z27.1 z27.2 d27 k27 2 = true := by
  change pairRows.all q27 = true
  apply joinRows 40 step27_0
  apply joinRows 40 step27_1
  exact step27_2

theorem tray27 : OddFour.Cells.check roots z27.1 z27.2 d27 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table27 single27 double27
theorem pass27 : certifyFull roots z27.1 z27.2 d27 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray27,by decide +kernel⟩
theorem ready27 : readyFull (base roots) (OddTwo.Small.colour z27.1) z27.2 := wordFull lab tri pass27
def batch : Palette := [z24, z25, z26, z27]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready24
  · exact ready25
  · exact ready26
  · exact ready27
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B24


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B28
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [56, 196, 266, 336, 416]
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

def z28 : ℕ × Shade := ((recBits% 11 0x741d41a810aa1441280d0160231148088910a06408608c09232144104808910c1482884a092120238320620c0128240320600700d), 5)
def d28 : Data := ⟨![[(2, 8), (3, 1), (4, 2), (6, 7), (8, 0)], [(0, 2), (4, 4), (6, 0), (7, 3), (8, 6)], [(1, 8), (3, 2), (5, 7), (7, 4), (8, 1)], [(1, 1), (3, 4), (5, 3), (7, 7), (8, 2)]], ![[[12], [72]], [], [[34], [34, 144], [34, 260]], [[34], [12, 34], [34, 136]]]⟩
def k28 : Cache := ![(recBits% 11 0x68bd16a2b41e835055a8b4d682ac556aa95428d518a2d45289510a1d432853c8788f09e02d85a8a714c296528a494728a2e05b8b615c2b4558aa1522a0538a614a1a0338650bc16c2d0590b01582003e0620c01782d0440841001f03806c0d0130240440800f),(recBits% 11 0x345e8b514a1141e832d45a4b41552a9550a3945a8a512a1d431e33c2780b616b2d25a0a714d294524a41461702dc5b0b51682b8568ac1562a4540a70ce1983205e0ba1702d0590b015c2003f07c0f41e03105e0b81102003e0780e81c03404808810),(recBits% 11 0xd16a2b45284506a0ab4968ad0558aa95428e518a2d44a8750ca14f21e33c2780b616b2d4538a614b29051ca314516e2d45a0ae15a2a4530a50d019c330650c81782e85b0b21602b8560800fc1e0310600bc168220420800f81d03806c0d01902604808810),(recBits% 11 0xd17a2d45283d06a0ab51692d1558aa95428e518a2d44a8750ca14f21e33c2780b616b2d45a0a714d298524a414728c2e05b8b515a2ac548a814a1a0338660ca1902f05c0b61642c0570ac1542003e0780c41802d0440840f81d03806c0d01902604808810)]
theorem table28 : correct roots z28.1 d28 k28 = true := by decide +kernel
theorem single28 : fast roots z28.1 z28.2 d28 k28 1 = true := by decide +kernel
def q28 := quick z28.1 z28.2 d28 k28 2
theorem step28_0 : (pairRows.take 40).all q28 = true := by decide +kernel
theorem step28_1 : ((pairRows.drop 40).take 40).all q28 = true := by decide +kernel
theorem step28_2 : ((pairRows.drop 40).drop 40).all q28 = true := by decide +kernel
theorem double28 : fast roots z28.1 z28.2 d28 k28 2 = true := by
  change pairRows.all q28 = true
  apply joinRows 40 step28_0
  apply joinRows 40 step28_1
  exact step28_2

theorem tray28 : OddFour.Cells.check roots z28.1 z28.2 d28 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table28 single28 double28
theorem pass28 : certifyFull roots z28.1 z28.2 d28 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray28,by decide +kernel⟩
theorem ready28 : readyFull (base roots) (OddTwo.Small.colour z28.1) z28.2 := wordFull lab tri pass28
def z29 : ℕ × Shade := ((recBits% 11 0xe82a830a209c0680b011893114849052020940c810c1180244410718901122204284a090114220310600981281a0320600b00f), 2)
def d29 : Data := ⟨![[(0, 0), (1, 6), (4, 1), (7, 8), (8, 3)], [(1, 4), (3, 5), (6, 3), (7, 1), (8, 6)], [(4, 6), (5, 0), (6, 8), (7, 3), (8, 5)], [(2, 5), (3, 7), (4, 4), (5, 6), (8, 0)]], ![[[3], [17]], [[72]], [[96], [17, 96], [96, 144]], [[20], [9, 20]]]⟩
def k29 : Cache := ![(recBits% 11 0x68b515a2942283d065a8b45682ac554aa54728c514a2543a863c878cf11e13c05b0b596a2d25a0a714d298524a41461702dc5a8b415a2b0550a915029c530680ce1942f05d0b41602b03f07c0f41e0310600bc110210400780e81c03606809811),(recBits% 11 0x68bd16a2b45284507a0d4156a2d25a2b41562aa550a394628b512a1d429e43c6780b616b29c534a594928c5145c0b616a2d0570ad1562a4540a714c294340670cc1943205e0ba1702c8580ac1542003f0780c01782d0440841001f03a0700d81a02604808810),(recBits% 11 0x345e8ad14a1141e835055a8b4968aac554aa14728c516a2943a8650a78cf016c2d65a4b414e29a528a494828c5145c0b716c2d0570ac1542a4540a714a1a0338660ba1702d8590ae1582003e07a0f01883005e0b81102104007c0f01d03806c0d0190260480800f),(recBits% 11 0xd17a2d45684507a0ab5169ad0556aa95428e51aa3145a8a512a2143a863c8788f096c2d65a0a694c296528a494828e518a28b816c2d4570ac1562a8548a714c294338650bc1742d8590b01582a84007e0f81882f05a0881082003a0700d0130240440800f)]
theorem table29 : correct roots z29.1 d29 k29 = true := by decide +kernel
theorem single29 : fast roots z29.1 z29.2 d29 k29 1 = true := by decide +kernel
def q29 := quick z29.1 z29.2 d29 k29 2
theorem step29_0 : (pairRows.take 40).all q29 = true := by decide +kernel
theorem step29_1 : ((pairRows.drop 40).take 40).all q29 = true := by decide +kernel
theorem step29_2 : ((pairRows.drop 40).drop 40).all q29 = true := by decide +kernel
theorem double29 : fast roots z29.1 z29.2 d29 k29 2 = true := by
  change pairRows.all q29 = true
  apply joinRows 40 step29_0
  apply joinRows 40 step29_1
  exact step29_2

theorem tray29 : OddFour.Cells.check roots z29.1 z29.2 d29 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table29 single29 double29
theorem pass29 : certifyFull roots z29.1 z29.2 d29 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray29,by decide +kernel⟩
theorem ready29 : readyFull (base roots) (OddTwo.Small.colour z29.1) z29.2 := wordFull lab tri pass29
def z30 : ℕ × Shade := ((recBits% 11 0x3a0ea1541a810aa144046249092022244282103205408604c0123214424828e1124244450891102182804608a0c41801b02c0500680c), 5)
def d30 : Data := ⟨![[(1, 2), (4, 8), (6, 1), (7, 0), (8, 4)], [(2, 2), (3, 1), (4, 4), (6, 0), (8, 6)], [(1, 4), (2, 7), (5, 0), (7, 2), (8, 3)], [(0, 8), (3, 7), (4, 3), (5, 1), (8, 2)]], ![[[18], [130], [18, 257]], [[20], [260], [20, 66]], [[34], [260], [130, 260]], [[257], [12, 257]]]⟩
def k30 : Cache := ![(recBits% 11 0x345a8ad14a1141a82ad45a4b41562aa552aa14728b512a1d432853c878cf09e02d85acb414e29a52ca494828c2e05b8b616a2d0570ad1582ac540a714c294340670c81782e0590b015c2a84007e0f81e83c0620bc1702d0440841001d03806c0d01902604808810),(recBits% 11 0xd16a2b42283d055a8b4d68ad0556aa95428e51aa3145289510a1d432853c8788f09e02d85a8b414c296528a494728c2dc5b0b515c2b4560ab1542a4540a614a1a03385e0b61682c0560aa1001f83e0620bc168220420800f81d03806c0d0130240440800f),(recBits% 11 0xd17a2942283d06a0ab51692d15a0ab1552a9550a394628b512a1d429e33c2780b616b2d45a4b414e29a530a594928e518a28b816e2d0570ad1522a0530680ce1983205e0ba16c2c8580ae1582a83f07c0f01883005c0b4110210400740e01b03204808810),(recBits% 11 0x1a2f45a8ad14a0f4196a2d35a2b41562ab554aa14728c516a2944a8850e790f09e02d85acb514e29a530a594a29051ca30b816c2d45a0ae1582a8548a714c1a0328640bc1742d85a0b21602b04007e0f01883005e0881082003e0740e01b03404c09010)]
theorem table30 : correct roots z30.1 d30 k30 = true := by decide +kernel
theorem single30 : fast roots z30.1 z30.2 d30 k30 1 = true := by decide +kernel
def q30 := quick z30.1 z30.2 d30 k30 2
theorem step30_0 : (pairRows.take 40).all q30 = true := by decide +kernel
theorem step30_1 : ((pairRows.drop 40).take 40).all q30 = true := by decide +kernel
theorem step30_2 : ((pairRows.drop 40).drop 40).all q30 = true := by decide +kernel
theorem double30 : fast roots z30.1 z30.2 d30 k30 2 = true := by
  change pairRows.all q30 = true
  apply joinRows 40 step30_0
  apply joinRows 40 step30_1
  exact step30_2

theorem tray30 : OddFour.Cells.check roots z30.1 z30.2 d30 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table30 single30 double30
theorem pass30 : certifyFull roots z30.1 z30.2 d30 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray30,by decide +kernel⟩
theorem ready30 : readyFull (base roots) (OddTwo.Small.colour z30.1) z30.2 := wordFull lab tri pass30
def z31 : ℕ × Shade := ((recBits% 11 0x741680a870460340562490920a4044288105209408608c0922242480841051c224045089110214420520a21242403304c0900d01802c0540a00e), 2)
def d31 : Data := ⟨![[(3, 6), (4, 4), (6, 3), (7, 0), (8, 1)], [(2, 0), (4, 5), (5, 4), (7, 8), (8, 3)], [(2, 3), (3, 1), (5, 8), (6, 0), (8, 4)], [(1, 8), (3, 4), (5, 0), (6, 5), (8, 7)]], ![[[136]], [], [[12], [36]], [[34], [72], [9, 34]]]⟩
def k31 : Cache := ![(recBits% 11 0x345e8b515a2942283d065a8b49682ac552a394628b50ea19429e43c6784b616b2d2534a594a292520a314516e2d85a8b415c2b4560ab1542a4540a614a1a0338660bc1742d0590ae1542003f07c0f41883005e0b81102104007c0f01d03806c0d0190260480880f),(recBits% 11 0xd17a2d45684507a0d4156a2d25a0aa954aa851ca3145a8a512a1d432853c878cf09e02d85acb51692d0538a694c296528a494828e518a28b816e2d4570ad1562a8540a614a1a0338660ba1702d0590b015c2003e07a0c41802f05a0881082003a0700d81a0260480800f),(recBits% 11 0x1a2f45a8ad08a0f41a82ad45a6b4968ad0558aad5528e51aa3145a8a512a2143a853c8784f016c2d45a0a714c294524a394628a2e05b8ae15a2ac550a9150298340670cc1942f05d0b816c2c8570ac1542003f0620c01782d0440841001f03a0700d81a0240440800f),(recBits% 11 0x1a2f45a8ad14a1141e835055a6b4968ad0558aad552a851ca354628b512a2143a8650a790f09e02d45a0a714c296524a394628a2e05b8b51682b4558a9150298528680ce198328640bc1742e05b0b21602b0550800fc1f03105e0b41102003e0700d81a03204c09011)]
theorem table31 : correct roots z31.1 d31 k31 = true := by decide +kernel
theorem single31 : fast roots z31.1 z31.2 d31 k31 1 = true := by decide +kernel
def q31 := quick z31.1 z31.2 d31 k31 2
theorem step31_0 : (pairRows.take 40).all q31 = true := by decide +kernel
theorem step31_1 : ((pairRows.drop 40).take 40).all q31 = true := by decide +kernel
theorem step31_2 : ((pairRows.drop 40).drop 40).all q31 = true := by decide +kernel
theorem double31 : fast roots z31.1 z31.2 d31 k31 2 = true := by
  change pairRows.all q31 = true
  apply joinRows 40 step31_0
  apply joinRows 40 step31_1
  exact step31_2

theorem tray31 : OddFour.Cells.check roots z31.1 z31.2 d31 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table31 single31 double31
theorem pass31 : certifyFull roots z31.1 z31.2 d31 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray31,by decide +kernel⟩
theorem ready31 : readyFull (base roots) (OddTwo.Small.colour z31.1) z31.2 := wordFull lab tri pass31
def batch : Palette := [z28, z29, z30, z31]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready28
  · exact ready29
  · exact ready30
  · exact ready31
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B28
