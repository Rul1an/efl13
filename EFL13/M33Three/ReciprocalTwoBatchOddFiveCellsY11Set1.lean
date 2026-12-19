module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y11.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0xe0ac1350e514a082504608405808e05c025144081c91121240448828c01262243104a090118228440520a0130250300580a00e), 2)
def d16 : Data := ⟨![[(3, 8), (4, 6), (5, 7), (7, 4), (8, 0)], [(1, 8), (4, 3), (6, 1), (7, 0), (8, 4)], [(0, 1), (1, 7), (2, 6), (5, 4), (7, 5)], [(2, 3), (4, 0), (6, 6), (7, 7), (8, 1)]], ![[[24], [24, 33], [24, 260]], [[66], [24, 66], [66, 257]], [[3], [5], [6]], [[260], [66, 260]]]⟩
def k16 : Cache := ![(recBits% 11 0x345e8ad14a1141e83505558aa954a8950ea18b616b2d2560ab1552a8534a614b294524a414728c5147a0f31e02e05b8b515c2b4558aa1502985287c0f41782e85c0b41642c05507e0f81e83606a0d0198310600bc1102104007c0f01d03806c0d0190260440800f),(recBits% 11 0x68bd16a2b45284507a0aab154aa8512a1d4316c2d65a4b41572aa550a714b292520a31451e83cc780b816e2d85a8ae15a2b0558a914e2985287b0f41e02f05d0b81642c0570aa1001f03d0780d81a8340620c01782e05a0881081f03a0700d81a03204808810),(recBits% 11 0x34628bd14a1342283d06556aa954a8850ea18b616b2d45a0ac1552a8538a694c294524a414728c3d0790f11702d45a0ae1582a8548a714c1f03d0790f01742e05a0b21602b84007e0f41e03606a0d0190310600b81102103806809811),(recBits% 11 0x345a8ad08a0f419552a9550a2543a8650a5b0b49682b055caa94e29a528a494828c514798f21e02e05b8b616a2b8568ac1562a8548a814e2943e07b0f41e02f05d0b81682c8570aa1001f83e06c0d41a0330620c01702d0420800f81d03806c0d0130240440800f)]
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
def z17 : ℕ × Shade := ((recBits% 11 0xe0ba8550650ca0825042033804a4889102052244448810920e3044508610818c2484808c114220310540a41402604a0600a814), 4)
def d17 : Data := ⟨![[(2, 6), (4, 0), (6, 3), (7, 7), (8, 1)], [(1, 6), (3, 1), (6, 5), (7, 3), (8, 2)], [(1, 5), (4, 1), (5, 8), (7, 6), (8, 0)], [(0, 1), (2, 8), (4, 5), (5, 6), (7, 0)]], ![[[68]], [[66], [136], [66, 136]], [], [[33], [36], [17, 36]]]⟩
def k17 : Cache := ![(recBits% 11 0xd17a2d45684507a0d415562aa552aa144a8750ca14b616b2d0560aa94e29a52ca5149290518a28f41e63c8780b816e2d8570ad1582ac550a915029c530a50f81ec3d0780bc1742d0590ae1542003f07c0f41b0340660c81883005e0b81082003e0740e01a0260480880f),(recBits% 11 0x68bd15a2942283d06a0aab15428750ca14b616b2d0560ab9552a8534a5949290518a28f31e43c4780b816e2d85a8b415c2b4560ab1522a0530a50f81ec3d0780bc1702d8590b015c2b05507e0f81e03606a0d01883005e0881082003a06c0d01902604808810),(recBits% 11 0xd17a2d45684507a0d415562aa552a2543a8650a5acb51692d0560ab9562aa550a714d29852ca494828c5147a0f31e02dc5a8b415c2b4558a91502983e07b0f01782e85c0b21602b8550800fc1f03d0780d81a8340660c41782e05a0881082003a0700d81a03204808810),(recBits% 11 0x34628bd14a1342283d06556aa55428850ea18b596a2d25a0ac1572ac550a714d29852ca514929051c7a0f11e02d85a0ae1582ac550a914c1f03d8780bc1742d85a0b21602b04007e0f81e03606a0d0198320620bc170220420800e81c03604808810)]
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
def z18 : ℕ × Shade := ((recBits% 11 0x382b04e08a8728a50404704e0528a5040e48489105208308608c012222c4306009412019031054098128240300580a00d), 0)
def d18 : Data := ⟨![[(0, 6), (1, 3), (6, 7), (7, 1), (8, 2)], [(3, 8), (4, 6), (5, 3), (6, 5), (7, 4)], [(1, 6), (2, 7), (5, 1), (7, 2), (8, 3)], [(2, 8), (3, 3), (4, 4), (6, 1), (8, 6)]], ![[[3], [65], [257]], [], [[6], [36]], [[12], [24], [68]]]⟩
def k18 : Cache := ![(recBits% 11 0xd17a2d4568a507a0cab1552a9550a2543a862d65a4b41582ae554aa14e29a528a49481e83cc788f016e2d85a8b415c2b4560aa1522a0538a60f81e83c8780bc1742e05a0b21602b8560800fc1f03d06c0d41a0320620c0170220400780e81c03606809011),(recBits% 11 0x1a3145e8b515a2942684507a0d41555aaa552a2143a862d85a8b49562aa550a714c296528a494628a3d0798f01702dc5a8b415c2b4558a814c2943e07b0f41782e05a0b21602b8550800fc1f0350680cc1883005e0b81102104007c0f01d0360680c8130240440800f),(recBits% 11 0x345e8b514a1141a82aac554aa55428950ea194296c2d45a4b41582ae558aa14e29a530a594828e518a28f41e63c05c0b415c2b4558a91502985287c0f61e43c05e0ba1702d8590b015c2b0550800fc1f03606a0d0198310600bc168220420740e01b03204c08810),(recBits% 11 0xd17a2d45683d06a0aab155aaa550a254428750c5b0b51682b0554a714c296528a494728a3d0798f11e02e05b8b616a2b8568ac1562a4540a614a1f03c05e0ba16c2d0590b01582a83f07c0d81a8320620c01782d0440800f81d03806c0d0130240440800f)]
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
def z19 : ℕ × Shade := ((recBits% 11 0x705609c1150650ca082504129251444819021222424808910b2083004988a11221842884092120238300540a0130250320540a00e), 0)
def d19 : Data := ⟨![[(4, 7), (5, 2), (6, 5), (7, 8), (8, 1)], [(2, 7), (3, 8), (4, 5), (7, 2), (8, 4)], [(0, 2), (5, 5), (6, 6), (7, 3), (8, 8)], [(3, 2), (4, 4), (6, 3), (7, 1), (8, 6)]], ![[[48], [48, 66], [48, 129]], [[136], [260], [136, 260]], [[129], [66, 129]], [[136]]]⟩
def k19 : Cache := ![(recBits% 11 0xd17a2b45284507a0d415562aa552aa144a8650a5b0b59692b055caa95429c52ca514828c514798f21702d85a0ae15a2b0550a915029c3e07b0f41e42f05d0b816c2c8570ac0fc1f03d0780d81a8330640c41802f05c0b4110210400780e81c0360680c8130240440800f),(recBits% 11 0xd17a2b42283d06a0aaa95428950ca14b616b2d455cab15529c534a614a292520a394628a3d0798f11e02e05b8b615c2b4560ab1542a4540a714c1f03d8780bc1742d85a0b21602a84007e0f81b0350640c41802f05a0881001f03a0700d81a0240440800f),(recBits% 11 0x68bd16a2942283d06558aa954aa8512a1cb616b2d25a0ac1572aa550a694b294524a41461e83cc790f016e2d85a0ae15a2a8548a814e1f03d87a0f21e02f05c0b61682c0570ac1001f83e07a0f01b0350680c81883005c0881082003e0740d81a02604808810),(recBits% 11 0x1a2f45a8ad14a1141e83505558aa944a8750ca14b616b2d2560ab95429c534a594a292518a28f41e43c05c0b716c2d45a0ad1582ac550a915029c530a50f81ec3d05e0ba1682c8580ae1542003e07a0d81a8340660c01782e0440841001f03a0700d0190260480880f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y11.B16


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y11.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0xe0ac11506a04a2943041c122140a810919122224408410620a30860091114224440870c41843004a0880c41802604806c0b00d), 4)
def d20 : Data := ⟨![[(1, 6), (3, 1), (6, 5), (7, 7), (8, 8)], [(1, 3), (2, 5), (5, 0), (7, 6), (8, 7)], [(2, 6), (4, 8), (5, 3), (6, 2), (7, 1)], [(4, 6), (5, 1), (6, 0), (7, 8), (8, 2)]], ![[[66], [72], [34, 72]], [[34]], [[36], [17, 36]], []]⟩
def k20 : Cache := ![(recBits% 11 0xd17a2d45284507a0d415562aa550a2543a8650a5acb41582aa550a714d292520a30f41e63c4780b816e2d85a8b415c2b0558a814e2985287c0f41e02f05d0b816c2c8580ae1542003f07c0f01b0350680c41802d0420800f81d03806c0d01902604808810),(recBits% 11 0x345e8b514a1141a82aac554aa55428950ea18b616b2d45a4b41572ac550a714d29852ca494728c5147a0f31e02e05b8b415a2ac548a814c2943d87a0f21e02f05d0b816c2c8580ae1582a84007e0f81b0350660c41802f05a0881082003a0700d81902604808810),(recBits% 11 0xd17a2d45684d08a0f41a82aaa552aa14428650a5b0b51682b0558aa94c296528a494728c3d0798f01702d4570ad1562a8548a814a1f03d87a0f01782e85c0b41602b8550800fc1e83606a0d0198320620c01782e05a0881082003a0700d81a0260440800f),(recBits% 11 0xd17a2d45284506a0aaa954aa8512a1d432852d85a4b41582ae554aa14e29a528a494828c3d0798f216e2d85a0ae15a2b0550a914e2943e07b0f41e42f05d0b816c2c8580ae1001f83e07a0f01b0350660c81883005e0b81682204007c0f01d03806c0d0190240440800f)]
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
def z21 : ℕ × Shade := ((recBits% 11 0x382aa154194104e02c044a294110a0724448089109210410618921222284488810c210310610c0128240450560980c81602a0500700d), 8)
def d21 : Data := ⟨![[(1, 1), (3, 6), (5, 3), (7, 5), (8, 2)], [(3, 3), (4, 1), (5, 4), (6, 7), (8, 0)], [(2, 5), (4, 0), (5, 2), (7, 1), (8, 7)], [(0, 0), (2, 1), (4, 4), (7, 6), (8, 5)]], ![[[136], [34, 136], [66, 136]], [[24]], [], []]⟩
def k21 : Cache := ![(recBits% 11 0x68bd16a2b45284506a0aaa95428950ea194296c2d45a0ac1572ac554aa14e29a52ca494828e5187a0f31e23c05c0b71682b8568ab1522985287c0f61e83c05e0b816c2c0570ac1542003f07c0f01b0350680c41802f05a0841001f03a0700d81a03204c09011),(recBits% 11 0x1a2f45a8ad14a1141e832ac556aa954a89510a1d432852d85a8b49582aa550a714c296524a39451e83cc780b816e2d45a0ae1562a8548a814c2943e07a0bc1742e05a0b21602b85507e0f81e83606a0d0198310600b81102104007c0f01d0360680c8130240440800f),(recBits% 11 0x1a2f45a8ad08a0f41a82aac552aa144a8750ca14b616b2d45a4ac1572ac554a714d29852ca514928e518a28f41e63c05c0b716a2b4558aa1522a05307b0f41e02f05d0b81642c0550800fc1f03606a0d0198320620c01782e05a0881081f03806c0d0130240440800f),(recBits% 11 0x68bd16a2942283d06558aa954aa8512a1d4316b2d45a4b41582ae550a714d29852ca514929051c7a0f31e23c05c0b61682b8568ac1562a8540a714c1f03d8790f01742d85a0b21602b04007e0f81b0350680cc190310600b8110210400780e81c03604c08810)]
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
def z22 : ℕ × Shade := ((recBits% 11 0xe09a8128a50411820e05c022240c81491121240448859051842484888a11222043861094124230440660941201802c0540a00e), 2)
def d22 : Data := ⟨![[(3, 1), (4, 7), (6, 6), (7, 5), (8, 8)], [(2, 5), (4, 3), (6, 0), (7, 8), (8, 6)], [(1, 3), (3, 6), (5, 0), (6, 5), (7, 1)], [(1, 5), (4, 8), (5, 1), (7, 7), (8, 4)]], ![[[72]], [[260], [66, 260]], [[10]], [[34], [48]]]⟩
def k22 : Cache := ![(recBits% 11 0x1a2f45a8ad14a1141e83505558aa954a8950ca14b616b2b055caa95429a52ca5149290518a28f41e63c8780b816e2d45a0ae15a2b0550a814e2985287c0f61e82f05d0b41642b85507e0f81e83606a0d0198310600bc170220420800f81d03806c0c8130240440800f),(recBits% 11 0x1a2f45a84506a0aab1552a9550a1d432852d85acb49682b055caa94e296528a494828c5147a0f31e43c05b8b616a2b8568ac1562a8548a714c2943e07b0f41e02e85c0b41642c0570800f81e83606a0cc190310600bc168220420800f81d03806c0d0130240440800f),(recBits% 11 0x68c517a2d45684d08a0d41555aaa550a2143a852d85a8b41582ac554aa14e29852ca494728c5147a0f31e23c05c0b71682b8568ab1522a0530a50f81ec3d0780bc1742e0590ae1582a84007e0f81e03606a0c41802f0420800f81d03806c0d01902604808810),(recBits% 11 0x345e8b515a2942283d06a0aaa954aa8512a1d432852d85a8b49682ae558aa95429c534a614929051ca31451e63c05c0b716a2d0570ab1522a05287c0f61e83c05e0ba1702c8580ae1001f83e0780d81a8340660c41802f05c0b41102103e0740d81a03204808810)]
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
def z23 : ℕ × Shade := ((recBits% 11 0xe0894328209c05706945112212424488890a20c414820c21823004908a110210310600941242303004e0680c81802c0500680c), 1)
def d23 : Data := ⟨![[(1, 8), (4, 3), (5, 0), (7, 5), (8, 7)], [(2, 0), (3, 7), (4, 8), (5, 2), (7, 3)], [(0, 6), (3, 4), (6, 3), (7, 7), (8, 5)], [(1, 2), (2, 3), (6, 5), (7, 4), (8, 6)]], ![[[34], [48]], [[48], [48, 129]], [[65], [136], [24, 65]], [[66], [68], [66, 260]]]⟩
def k23 : Cache := ![(recBits% 11 0x1a2f45a8ad08a0f41a82aac554aa55428950ca14b616b2d45a4b41582ae558aa95429c534a614b29051ca31451e63c05c0b716a2d0570ab1522a0530a50f81e83c05e0ba1702c8580ae1542003f07c0f41e03606a0cc1883005e0b81082003e0740d81a03204c09011),(recBits% 11 0xd18a2f45684d07a0d41555aaa550a2143a862d85a8b41582ae558aa94e29a530a594a292520a39451e83c05c0b616a2b8560ab1542a4538a614a1f03d8780bc1742d85a0b21602b0550800fc1f03606a0d01883005a0881082003a0700d81a0240440800f),(recBits% 11 0x68bd16a2b45284507a0cab15528950ea18b616b2d0560ab95529c534a514928c3d0790f11e02e05b8b61682b4560ab1542a4540a714c1ec3d0780bc1742e05b0b21602b84007e0f81e03606a0d0190310600bc1102003e0780e01b03404c09010),(recBits% 11 0xd17a2d45284507a0caa954aa8512a1d432852d85acb49572a8538a5949290518a28f41e63c8788f01702d85a0ae15a2ac548a814e2985287c0f61e43c05d0b816c2c8570ac1542003f07c0f01b0350680cc1883005e0b8168220420800e81c03204c09011)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y11.B20


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y11.B24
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

def z24 : ℕ × Shade := ((recBits% 11 0x1c1550aa0ca194104603405808e051122140a810911202244448810b208308608c0120228440860c6120230440640a8148280340640b80d), 1)
def d24 : Data := ⟨![[(1, 0), (4, 4), (5, 8), (6, 3), (8, 5)], [(2, 3), (3, 2), (5, 6), (6, 0), (7, 7)], [(4, 3), (5, 0), (6, 4), (7, 5), (8, 8)], [(0, 6), (1, 3), (4, 2), (7, 8), (8, 0)]], ![[[34], [66], [17, 66]], [[68], [136], [68, 136]], [], [[3], [129], [129, 260]]]⟩
def k24 : Cache := ![(recBits% 11 0x345e8b515a2942283d06a0aab155aaa552aa144a8750ca14b51692d0560ab1552a8538a594928e518a28f41e63c05c0b716a2d0568ab1522a05287c0f61e02f05d0b81602b8550800fc1f03c06c0d41a0330620c01782e0440841001f03a0700d01902604808810),(recBits% 11 0xd18a2f45a84507a0d41555aa8510a1d4316c2d45a0ab15529c530a594a29251ca31451e63c4780b816e2d4570ad1562a8548a814c2943e07b0f41e02f05d0b816c2d0590b015c2b0550800fc1f0350680c81882f05a0881081f03a0700d81a0260480880f),(recBits% 11 0x345e8b515a2942283d06a0aab1552a9550a2543a862d85a4b41582ae554aa14d296528a494828c5147a0f31e42e05b8b61682b8560aa1522a05287b0f41e42f05d0b816c2c8570ac1001f83d0780d81a8340660c81883005e0b41102104007c0f01c0360680c8130240440800f),(recBits% 11 0x68bd15a2942283d06558aa954a8950e5b0b596a2d25a0ac1572ac554aa14e298528a494828e5187a0f31e23c05c0b716c2d45a0ae15a2b0550a915029c5307c0f21e02f05d0b41642c0560800fc1f03d0780d81a8340640c01782e0440841001d03606809812)]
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
def z25 : ℕ × Shade := ((recBits% 11 0x1c15822a14a080b011c0b804a4945282224428149112124044c84892122228430851081843004b08c110188270300580700d), 4)
def d25 : Data := ⟨![[(4, 6), (5, 5), (6, 1), (7, 0), (8, 8)], [(2, 5), (4, 1), (5, 8), (6, 6), (8, 2)], [(0, 1), (1, 3), (5, 2), (7, 8), (8, 6)], [(2, 3), (3, 5), (4, 2), (7, 1), (8, 7)]], ![[[48], [48, 68]], [[36], [68]], [[3], [129], [257]], [[12], [24]]]⟩
def k25 : Cache := ![(recBits% 11 0xd16a2b45284507a0d415562aa552a2543a8650a5b0b59692d055caa95429c534a594a292518a28f41e42e05b8b615c2b4560aa1522a0538a50f81ec3d0790ba1702d8590b015c2003f07c0f41e0360680cc1903005e0b81682204207c0f01d03806c0d01902604808810),(recBits% 11 0x68bd16a2b42283d06a0aab1552a9550a2143a8650a5b0b51692d0560aa94c296528a494728c5147a0f31e02e05a8ae15a2ac550a91502985287c0f61e83c05e0ba1682c8580ae0fc1f03d06c0d41a0330640c41802e05a0881082003a0700d81a0260440800f),(recBits% 11 0x345e8b515a2942283aaa552aa144a862d85acb51692d0560ab1552a8538a694a292520a39461e83cc788f016e2d45a0ae15a2a8548a814c1f03d87a0f01782e05a0b21602b8560800fc1e83c06c0d41a0320620bc170220420800e81c03606809011),(recBits% 11 0x1a2f45a8ad08a0f419562aa550a25432852d65a8b41582ae558aa94e29a52ca514929051ca31451e83cc788f01702dc5b0b515c2b4560ab1542a0538a614a1f03d85e0ba16c2d0590b01542003f06c0d41a0320620c01782d0440800f81d03806c0d0130240440800f)]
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
def z26 : ℕ × Shade := ((recBits% 11 0x382ea0d4094304a08c1080d011c022244281891111214424840c21242444488810e18c2504808c114220320600a0128240340500700d), 8)
def d26 : Data := ⟨![[(3, 0), (4, 2), (5, 5), (7, 7), (8, 6)], [(0, 2), (1, 0), (5, 7), (7, 5), (8, 1)], [(1, 2), (3, 7), (4, 1), (5, 0), (7, 3)], [(2, 3), (4, 6), (6, 5), (7, 2), (8, 4)]], ![[[136], [18, 136], [48, 136]], [[257], [34, 257], [66, 257]], [[10], [34], [17, 34]], [[68], [48, 68]]]⟩
def k26 : Cache := ![(recBits% 11 0x1a2d4568a508a0d415552a9512a1d432852d85acb51692b055cab15429c530a594a292520a39461e83cc780b716a2d0570ad1562a8548a814c2943e07b0f41782e85a0b215c2a84007e0f41b0350680cc1883005e0b81102104007c0f01d03806c0d0190240440800f),(recBits% 11 0xd17a2b45283d06558aa954aa8512a1d4316c2d65a8b49682b055cab15529c534a514929051c7a0f31e23c05c0b716a2d0570ad1542a4540a60f81ec3d0790f01782e05a0b21602b04007c0f41e0350680c81883005e0b8110210400780e01b03404c09011),(recBits% 11 0x68c517a2d45284d08a0f41a82aab554aa14428750ca14b616b2d45a0ac1572ac554a714d298524a394628a3d0788f01702d85a8b41582ac548a714c2943e07b0f01782e85b0b21602a84007e0f81e03606a0c01782d0440841001f03a0700d01902604808810),(recBits% 11 0x68bd16a2b42283505558aa95428750ca14b59692d0560aa94e29a52ca5149290518a28f31e43c05c0b716c2b8568ac1562a4540a714c2943e07b0f41e02f05d0b41642c0570aa1001f83d06c0d41a0330640c41802f05c0841001f03a0700d81a0260480880f)]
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
def z27 : ℕ × Shade := ((recBits% 11 0x704e0894528609c0670694110a0640a810911202244288490820a410608911202283104b08c110190310600a01381a0300580a80d), 5)
def d27 : Data := ⟨![[(3, 0), (4, 3), (6, 1), (7, 6), (8, 7)], [(3, 3), (4, 6), (6, 2), (7, 0), (8, 1)], [(0, 1), (2, 0), (5, 7), (6, 6), (8, 2)], [(1, 0), (2, 2), (4, 7), (5, 1), (7, 4)]], ![[], [[136]], [[5], [33], [5, 48]], [[34], [48], [12, 34]]]⟩
def k27 : Cache := ![(recBits% 11 0x345e8b515a2942283d06a0aab1552a950ea194296c2d65a4ac1572aa550a694b294524a41451e83cc790f01702dc5b0b415c2b4560ab1542a4540a714c1f03d87a0bc1742e05a0b21602b85507e0f81e83606a0cc1883005e0b81102104007c0f01d0360680c8130240440800f),(recBits% 11 0x345e8b515a2942283d06a0aab154a8950ea194296c2d65a4ac1572aa550a714d296528a494828c3d0798f01702dc5b0b515c2b4560ab1542a4538a614a1f03d87a0bc1742e05a0b21602b8550800fc1f03d06a0d0198310600bc170220420800f81e03a0700d8190260480800f),(recBits% 11 0x1a2f45a8a508a0f41955aaa552aa144a8850c5b0b51692d0560ab15429c52ca514928e518798f11e02e05b8b415c2b4558aa1522a03e07b0f41e43c05e0ba1702d85a0b21602b8560800fc1e03606a0d0198310600bc170220420800f01d03604808810),(recBits% 11 0x34628bd16a2942283d06a0aaad552a8510a194296c2d65a8b49682ae558aa14e29a52ca494828e518a28f41e02e05b0b41582ac548a714c1ec3c8780bc1742d8590b01582a84007e0f01b0340660c41802f05c0b4110210400740e01b03204c09011)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y11.B24


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y11.B28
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

def z28 : ℕ × Shade := ((recBits% 11 0xe0ac13822a04a294101a02b814a68851020624448489110216308608c0124244428840941182203205209c0c81802c0540a00c), 7)
def d28 : Data := ⟨![[(1, 6), (4, 2), (6, 4), (7, 1), (8, 8)], [(4, 6), (5, 8), (6, 3), (7, 0), (8, 2)], [(2, 2), (4, 3), (5, 1), (7, 5), (8, 4)], [(1, 5), (2, 1), (5, 4), (7, 6), (8, 3)]], ![[[18], [66]], [], [], [[6], [36], [6, 129]]]⟩
def k28 : Cache := ![(recBits% 11 0xd17a2d4568a508a0f419562aa552aa144a8650a5b0b59692b055caa95429a52ca494828c5147a0f31e43c05c0b716c2d4570ad1582ac548a814e2985287c0f61e83c05e0ba1642c0570aa1001f83d0780d81a8340600bc1702d0440841001f03a0700d81a03204c08810),(recBits% 11 0x1a2d4568a508a0f419562a9550a2543a8650a5b0b59692b055caa95429c534a514928c5147a0f31e42e05b8b615c2b0550a91502943e07a0f21782e85c0b61642c0570ac1001f83e07a0f01a8340660c81883005e0b41102103e0780e81c0360680c8130240440800f),(recBits% 11 0xd17a2d45684507a0d415562aa550a1d432852d85acb51692d0560ab15529c534a614b294524a414728c5147a0f31e02e05b8b515c2b4558aa1522a05287c0f61e83c05d0b81682c8570aa0fc1f03d06c0d41a0330620c01782e05a0881082003a0700d81a0260480800f),(recBits% 11 0xd17a2d45283d06a0aaa954aa8512a194296c2d45a4b41582ae558a714d29852ca494828e518a28f41e63c4780b81682b8568ab1502985287c0f61e83c8780bc1742d8590b015c2b04007e0f01b0350680cc1883005e0b8168210400740e01b03204c09011)]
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
def z29 : ℕ × Shade := ((recBits% 11 0x1c1750aa0d4094504129250442815021222424448810920830460091110218428630941141482804c0900d01902e0380680c), 0)
def d29 : Data := ⟨![[(3, 1), (4, 6), (5, 7), (6, 5), (7, 4)], [(1, 5), (2, 7), (6, 8), (7, 6), (8, 2)], [(4, 1), (5, 8), (6, 4), (7, 7), (8, 5)], [(2, 4), (3, 7), (5, 5), (7, 1), (8, 6)]], ![[[72]], [[6], [66]], [], [[260], [9, 260]]]⟩
def k29 : Cache := ![(recBits% 11 0x1a3145e8b515a1342283d06a0aaad552a9510a1d432852d85a8ac1562aa550a714c296528a494728c3d0798f01702dc5a8b415c2b4558a91502943e07b0f41742e05a0b21602b8550800fc1f03d06c0d41a0330620bc170220420800f01d03806c0d0190260480800f),(recBits% 11 0x68bd16a2942283d06a0aaa954aa8512a1d432852d85a4b41582ae550a694b292520a31451e83cc790f11e02dc5b0b415c2b4560ab15229c530a50f81ec3c8780bc1742e05b0b015c2b0550800fc1f03c06c0d41a0330620c01782e0440800e81c03204c09011),(recBits% 11 0xd17a2d45684507a0d415562aa552aa144a8750ca14b616b2d25a0ac1572aa550a714d296528a494828c3d0798f21702dc5b0b415c2b4560a915029c5287c0f61e82f05d0b61642c0570ac1001f83e07a0f01b0350680cc1903005e0b8168220420800f81e03a0700d8190260440800f),(recBits% 11 0x1a2d45684507a0d415562aa550a2543a8650a5acb51682b055cab15529c534a614b294524a394628a3d0798f11e02e05b8b515c2ac550a814c2943e07b0f41e02f05d0b816c2c8580ae1582a84007e0f81b0350680c81883005a0841001f03a0700d81a0260480880f)]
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
def z30 : ℕ × Shade := ((recBits% 11 0x6a0d4094304e034057049411122040e48c89110214424610c118024848889110210250460880c8188300500941201902c0380680c), 1)
def d30 : Data := ⟨![[(1, 5), (3, 4), (5, 8), (6, 2), (7, 6)], [(2, 0), (4, 2), (5, 5), (7, 3), (8, 7)], [(4, 8), (5, 0), (6, 7), (7, 2), (8, 5)], [(0, 2), (1, 8), (3, 6), (7, 7), (8, 4)]], ![[[66], [72], [136]], [[48]], [[48], [48, 136]], [[3], [129], [257]]]⟩
def k30 : Cache := ![(recBits% 11 0x34628bd15a2942283d06a0aaad5528850ca14b61682b0558aa94c296524a394628a3d0798f11e02dc5a8b415c2b4558a91502985287c0f61e83c05e0ba1702c8580ae1582003f07c0f01b0350680c41802f05a0881001f03a0700d81902604808810),(recBits% 11 0x1a2f45a8ad08a0f41a82aac552aa144a8750ca14b616b2d45a4b41582ae554a714d29852ca514929051ca30f31e02e05b8b515c2ac550a91502985287c0f61e82f05d0b81682c8580aa0fc1f03d06c0d41a0330640c41782e05a0881082003a0700d81a0240440800f),(recBits% 11 0xd17a2d45684507a0d415552a9550a2543a862d85acb49572aa550a714d296528a494828a3d0798b816e2d85a0ae15a2b0550a915029c5287c0f61e82f05d0b816c2c0570ac1001f83d0780d81a8340660c81883005e0b81682204007c0f01d03806c0d0190260480800f),(recBits% 11 0xd17a2d45284506558aa55428950e5b0b59682b055cab1552a8538a694a292520a39461e83c8788f01702dc5a8b415c2b4560aa1522a0538a60f81ec3c8780ba1702d0590b015c2b04007a0f01b0350640c41802e0440841001c03606809811)]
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
def z31 : ℕ × Shade := ((recBits% 11 0x38270454294301a02c047069492820640a48890920224444849041843044909112022030860094124240470600ac1301a02a0500700c), 4)
def d31 : Data := ⟨![[(1, 0), (2, 8), (4, 1), (7, 7), (8, 5)], [(0, 2), (5, 3), (6, 5), (7, 1), (8, 6)], [(1, 6), (3, 5), (4, 0), (7, 2), (8, 8)], [(3, 6), (4, 2), (5, 5), (6, 0), (8, 1)]], ![[[18], [260], [18, 260]], [[65], [129], [48, 65]], [[10], [136]], [[48], [48, 65], [48, 260]]]⟩
def k31 : Cache := ![(recBits% 11 0x1a2f45a83d06a0aab1552a9512a1d432852d85a8b49682b055cab15429c534a614b292520a31451e83cc788f01702d85a0ae15a2ac548a814e2983e07b0f21e02f05b0b21602a84007e0f01b0350680c41802f05c0b4110210400740e01b03204808810),(recBits% 11 0x345e8b515a2942283d06558aa954aa850ea18b616b2d25a0ab9552a8538a694b292518798f21e02e05b8b61682b8560aa1522a05387c0f61e83c05e0ba1702d85a0b21602b8560800f81e83c06c0d41a0330640c41802f05c0881082003e0780e81c03604c09010),(recBits% 11 0x345e8ad14a1141e83505558aa144a8750c5b0b596a2d0560ab9562aa538a614b292520a394628a3d0798f11702dc5b0b51682b8568ac1562a4540a614a1f03d8780bc1742d8580ac1542003f07c0f01a8340620c01782d0440841001f03a0700d81a03204c09011),(recBits% 11 0x68b515a2942283d06a0aab1552a9512a2143a862d85a8b49582ac554a714c29451ca31451e83cc5c0b716a2d0568ab1542a4530a50f81ec3d05e0ba1702d0590b015c2a83f07c0f41b0350680cc1883005e0b81102104007c0f01d03806c0d0190260480800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y11.B28
