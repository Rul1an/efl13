module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B32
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

def z32 : ℕ × Shade := ((recBits% 11 0x1d05a074042a85104e0331248288d041832424248410620a410710e112224045086108140258450880c8188300480580a80d), 7)
def d32 : Data := ⟨![[(4, 4), (5, 0), (6, 1), (7, 3), (8, 6)], [(2, 2), (3, 4), (6, 6), (7, 5), (8, 3)], [(1, 6), (3, 0), (5, 1), (6, 5), (8, 2)], [(2, 5), (3, 3), (5, 2), (7, 6), (8, 1)]], ![[], [[72]], [[72], [34, 72], [72, 130]], [[36], [36, 130]]]⟩
def k32 : Cache := ![(recBits% 11 0x1a2f45a8ad14a1141e832d45a4b45562aa552aa14728b514a2543a853c878cf016c2d65a4b414e296528a494828c5145c0b61682b8568ac1522a0538a50d019c3285e0ba1702d8590ae1582003f07c0f41e0310600b8168220420800f01c0360680c8130240440800f),(recBits% 11 0x345e8b515a1141e82ad45a4b45562aa550a394628b514a2543a8650a790f19e13c05b0b594d296528a494828c5145b8b616a2b8568ac1542a4538a614a1a0338660ca1782e85c0b61682c0570ac1542003f07c0c41802f05a0881082003e0740e01a02604808810),(recBits% 11 0x345e8b515a2942283d06a0ab4d692d15a0ab155aaa550a3946a8b512a2143a853c8784f016a2d0538a614b29251ca31451702dc5a8b415c2b4558a914c294340670ca1902f05d0b816c2c8580ae1582a84007e0f81e0310600b4110210400740e01b03404808810),(recBits% 11 0x68bd16a2b42283d06a0ab5168ad0558aa95428c516a2944a8750ca14f21e33c2780b616b2d0538a694c294524a414728c5145c0b715c2b4558aa1522a0530670cc1942f05d0b816c2d0590b015c2a84007e0f81802f05a0881082003e0740d81a0260480800f)]
theorem table32 : correct roots z32.1 d32 k32 = true := by decide +kernel
theorem single32 : fast roots z32.1 z32.2 d32 k32 1 = true := by decide +kernel
def q32 := quick z32.1 z32.2 d32 k32 2
theorem step32_0 : (pairRows.take 40).all q32 = true := by decide +kernel
theorem step32_1 : ((pairRows.drop 40).take 40).all q32 = true := by decide +kernel
theorem step32_2 : ((pairRows.drop 40).drop 40).all q32 = true := by decide +kernel
theorem double32 : fast roots z32.1 z32.2 d32 k32 2 = true := by
  change pairRows.all q32 = true
  apply joinRows 40 step32_0
  apply joinRows 40 step32_1
  exact step32_2

theorem tray32 : OddFour.Cells.check roots z32.1 z32.2 d32 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table32 single32 double32
theorem pass32 : certifyFull roots z32.1 z32.2 d32 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray32,by decide +kernel⟩
theorem ready32 : readyFull (base roots) (OddTwo.Small.colour z32.1) z32.2 := wordFull lab tri pass32
def z33 : ℕ × Shade := ((recBits% 11 0x741680a850a608c1062090d10a2041482503205408608c0922242480859051242444808a10a210288490901182283204c0900b80c), 2)
def d33 : Data := ⟨![[(1, 7), (4, 5), (5, 8), (6, 3), (8, 1)], [(2, 6), (3, 8), (4, 1), (6, 5), (8, 7)], [(1, 5), (4, 7), (5, 1), (7, 0), (8, 6)], [(2, 5), (3, 1), (6, 0), (7, 4), (8, 8)]], ![[[18], [66]], [[72], [17, 72]], [[130], [36, 130]], [[12], [12, 66], [12, 257]]]⟩
def k33 : Cache := ![(recBits% 11 0xd16a2b45284507a0d4156a2d35a0ab1552a9550a3946a8c516a254428750c790f09e02d85a8b494e296524a394628a2e05b8b515c2b4558a914c294340670cc1902f05c0b21602b8550800fc1f03d0780c41802f05a0881082003e0740e01a03204808810),(recBits% 11 0x68bd16a2b42283d06a0ab5169ad0558aad552a851ca354628b510a1d432853c8788f096a2d0538a614a29251ca314516e2d85a8ae15a2b0558aa1522a0538a614a1a0338650bc1742d85a0b21602b04007e0f81882f05a0881082003e0740e01b0260480800f),(recBits% 11 0x345e8b515a2941e835055a8b49682ac554aa55428c516a2543a853c6784f016c2d65a8b414e29a530a594929051ca31451702dc5a0ae15a2ac548a814c294340670cc1902f05d0b81602b8550800fc1f03d0780c41802f05c0881001f03a0700d81a03204c09010),(recBits% 11 0x1a2f45a8ad08a0d415692d15a0ab1552a851ca3145a8a512a1d432853c878cf09e02d85acb414d296528a494828c5145c0b716c2d4570ac1562a8548a814e298528680ce1983285e0ba1702d85a0b21602b8560aa1001f0310600bc1102103e0700d81a0260480880f)]
theorem table33 : correct roots z33.1 d33 k33 = true := by decide +kernel
theorem single33 : fast roots z33.1 z33.2 d33 k33 1 = true := by decide +kernel
def q33 := quick z33.1 z33.2 d33 k33 2
theorem step33_0 : (pairRows.take 40).all q33 = true := by decide +kernel
theorem step33_1 : ((pairRows.drop 40).take 40).all q33 = true := by decide +kernel
theorem step33_2 : ((pairRows.drop 40).drop 40).all q33 = true := by decide +kernel
theorem double33 : fast roots z33.1 z33.2 d33 k33 2 = true := by
  change pairRows.all q33 = true
  apply joinRows 40 step33_0
  apply joinRows 40 step33_1
  exact step33_2

theorem tray33 : OddFour.Cells.check roots z33.1 z33.2 d33 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table33 single33 double33
theorem pass33 : certifyFull roots z33.1 z33.2 d33 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray33,by decide +kernel⟩
theorem ready33 : readyFull (base roots) (OddTwo.Small.colour z33.1) z33.2 := wordFull lab tri pass33
def z34 : ℕ × Shade := ((recBits% 11 0x3a0b40d428550a208c05808c4120a2244288105a06408608c01222424244988810a148288500921202203106009c0d01602a0380680c), 5)
def d34 : Data := ⟨![[(1, 6), (4, 8), (5, 4), (6, 3), (7, 0)], [(0, 4), (1, 0), (3, 2), (7, 3), (8, 1)], [(2, 0), (3, 4), (5, 3), (6, 8), (8, 7)], [(3, 1), (4, 6), (6, 7), (7, 4), (8, 0)]], ![[[18], [130]], [[257], [66, 257]], [[12], [36], [36, 136]], [[72], [136]]]⟩
def k34 : Cache := ![(recBits% 11 0xd18a2f45a8ad14a1341e835055a6b49682ab554aa55428d518a2143a8650a790f09e02d85a8b494e29852ca394628a2e05b8b415c2b4558a9150298528680ce1983205e0b81642c0570aa1001f03d0780c41802f05a0881081f03a0700d81a02604808810),(recBits% 11 0x68bd15a2941e832d45a2b41562a9550a394628a512a1d431e43c6788f09e02d85acb496829c534a514929051c5c0b716c2d45a0ad1582a8548a814c1a0338660ca1902f05c0b41602b8560800f41e0310600b8110210400740e01b03404c09011),(recBits% 11 0x68bd16a2b422835055a8b4d692d15a0aad552a851ca3145a8a512a2143a8650a790f09e02d85a8b414e29852ca514928e5185c0b515c2b4558aa1522a0530a50ce1983285e0ba16c2d0590b015c2b0550800fc1882f05a0881082003a0700d81a0240440800f),(recBits% 11 0x68bd16a2b45284507a0d4156a2d25a0ab154a8e518a2d4528950ea19429e43c6784f016c2d6538a694b294520a31451702dc5b0b51682b8568ac1562a4540a714c294340670c81782e85c0b41642c0570800fc1f03d0620c01782e0440800f81e03a0700d8190260480800f)]
theorem table34 : correct roots z34.1 d34 k34 = true := by decide +kernel
theorem single34 : fast roots z34.1 z34.2 d34 k34 1 = true := by decide +kernel
def q34 := quick z34.1 z34.2 d34 k34 2
theorem step34_0 : (pairRows.take 40).all q34 = true := by decide +kernel
theorem step34_1 : ((pairRows.drop 40).take 40).all q34 = true := by decide +kernel
theorem step34_2 : ((pairRows.drop 40).drop 40).all q34 = true := by decide +kernel
theorem double34 : fast roots z34.1 z34.2 d34 k34 2 = true := by
  change pairRows.all q34 = true
  apply joinRows 40 step34_0
  apply joinRows 40 step34_1
  exact step34_2

theorem tray34 : OddFour.Cells.check roots z34.1 z34.2 d34 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table34 single34 double34
theorem pass34 : certifyFull roots z34.1 z34.2 d34 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray34,by decide +kernel⟩
theorem ready34 : readyFull (base roots) (OddTwo.Small.colour z34.1) z34.2 := wordFull lab tri pass34
def z35 : ℕ × Shade := ((recBits% 11 0x741680a8550615429851042033114868851020840c814c192221442082904122240450840a4144280490901182203206209c0d80d), 5)
def d35 : Data := ⟨![[(1, 0), (2, 4), (5, 7), (6, 1), (8, 2)], [(3, 1), (4, 4), (5, 2), (7, 7), (8, 3)], [(3, 2), (4, 1), (5, 6), (6, 7), (8, 0)], [(0, 7), (1, 6), (4, 2), (6, 0), (8, 8)]], ![[[34], [260], [34, 260]], [[136], [34, 136]], [], [[3], [3, 96]]]⟩
def k35 : Cache := ![(recBits% 11 0x68b514a1141e82ad45a6b4968ad0558aad552a9550a394628b512a2143a8650a790f09e02d85a8b414e29852ca494728c5145c0b71682b8568a914c294340670c81782e85c0b61642c0570ac1542003f07c0f01883005e0b8168220420800e81c03604808810),(recBits% 11 0x345e8b515a1141e82ad45a4b41552a951ca3145a8950ea19429e43c6784f016c2d65a8a714d29852ca514828e518a28b716a2d0570ad1542a4540a60d01983205d0b81682c8580ae1542003f07c0f41883005e0b81102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x345e8b514a1141e835055a8b4d692d0558aad552a951ca354628a512a21432853c8784f016c2d45a4a714c296528a494728c5145c0b716a2d0570ad1562a8548a814a1a0330640bc1742e05a0b21602b8550800fc1e8310600bc170220420800f81e03806c0d01902604808810),(recBits% 11 0x1a2f45a8ad14a1141e832d35a2b41562ab554aa55428e51aa3145289510a1cf11e13c05b0b51692d0538a614a29251ca30b816e2d85a8b415c2b4560aa1522a0538a60d019c3285e0ba1682c8580ac1001f83e0780c01782e0420800f01d03606809812)]
theorem table35 : correct roots z35.1 d35 k35 = true := by decide +kernel
theorem single35 : fast roots z35.1 z35.2 d35 k35 1 = true := by decide +kernel
def q35 := quick z35.1 z35.2 d35 k35 2
theorem step35_0 : (pairRows.take 40).all q35 = true := by decide +kernel
theorem step35_1 : ((pairRows.drop 40).take 40).all q35 = true := by decide +kernel
theorem step35_2 : ((pairRows.drop 40).drop 40).all q35 = true := by decide +kernel
theorem double35 : fast roots z35.1 z35.2 d35 k35 2 = true := by
  change pairRows.all q35 = true
  apply joinRows 40 step35_0
  apply joinRows 40 step35_1
  exact step35_2

theorem tray35 : OddFour.Cells.check roots z35.1 z35.2 d35 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table35 single35 double35
theorem pass35 : certifyFull roots z35.1 z35.2 d35 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray35,by decide +kernel⟩
theorem ready35 : readyFull (base roots) (OddTwo.Small.colour z35.1) z35.2 := wordFull lab tri pass35
def batch : Palette := [z32, z33, z34, z35]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready32
  · exact ready33
  · exact ready34
  · exact ready35
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B32


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B36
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

def z36 : ℕ × Shade := ((recBits% 11 0x1d03a02a1541a810aa1441280ac4988a2244288105a043046009090820e38c4888a10c21442050092118130250320600b014), 8)
def d36 : Data := ⟨![[(1, 6), (3, 1), (4, 3), (5, 0), (7, 5)], [(3, 4), (4, 5), (5, 1), (6, 3), (8, 0)], [(0, 3), (2, 7), (5, 6), (6, 0), (7, 4)], [(1, 7), (3, 3), (6, 4), (7, 2), (8, 6)]], ![[[144], [9, 144], [66, 144]], [[96], [12, 96], [96, 260]], [[33], [33, 144]], [[72], [136], [136, 260]]]⟩
def k36 : Cache := ![(recBits% 11 0xd18a2f45a8ad14a1342283d06a0ab45682ab554aa146a8c516a2143a853c4784f016c2d65a8b414e29a530a494828e518a28b816c2d45a0ae1582ac548a714c294340670c81782e85b0b21602b0550800f81e0310600bc1102103e0700d81a03204c08810),(recBits% 11 0x345e8b515a1141e835055a6b49682ac556aa954a8e51aa3145a8a512a21432853c8780b616a2d2538a594a29251ca31451702dc5a8b415c2b4558a9150298528680ce1902f05d0b81682c8580ae0fc1f03d0620c01782e0440800f81e03a0700d8190240440800f),(recBits% 11 0xd17a2d45284d08a0f419692d15a0aad552a851aa3145a8a510a1d431e43c2780b616a2d25a0a714c296528a494728c2e05b8b415a2ac550a91501a0338660c81782e85c0b61682c0570ac1001f03c0620c0170220420800e81c03604c08810),(recBits% 11 0x68bd15a2941e835055a8b4968ad0558aa94728c516a2543a8650a790f19e13c05b0b414e29a52ca494828c5145c0b616a2d0570ad1562a4540a714c1a0338660ca1902f05c0b61642c0560aa1001f83e0780c01782d0440841001d03806c0d01902604808810)]
theorem table36 : correct roots z36.1 d36 k36 = true := by decide +kernel
theorem single36 : fast roots z36.1 z36.2 d36 k36 1 = true := by decide +kernel
def q36 := quick z36.1 z36.2 d36 k36 2
theorem step36_0 : (pairRows.take 40).all q36 = true := by decide +kernel
theorem step36_1 : ((pairRows.drop 40).take 40).all q36 = true := by decide +kernel
theorem step36_2 : ((pairRows.drop 40).drop 40).all q36 = true := by decide +kernel
theorem double36 : fast roots z36.1 z36.2 d36 k36 2 = true := by
  change pairRows.all q36 = true
  apply joinRows 40 step36_0
  apply joinRows 40 step36_1
  exact step36_2

theorem tray36 : OddFour.Cells.check roots z36.1 z36.2 d36 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table36 single36 double36
theorem pass36 : certifyFull roots z36.1 z36.2 d36 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray36,by decide +kernel⟩
theorem ready36 : readyFull (base roots) (OddTwo.Small.colour z36.1) z36.2 := wordFull lab tri pass36
def z37 : ℕ × Shade := ((recBits% 11 0x1d05a0740542a830a6144106229091122040e48c851052083804908b10c210288500941202282604a0900d0190300580a80c), 7)
def d37 : Data := ⟨![[(0, 4), (1, 2), (3, 6), (7, 3), (8, 8)], [(3, 2), (4, 0), (5, 3), (7, 1), (8, 4)], [(2, 5), (3, 4), (4, 8), (5, 6), (8, 2)], [(2, 8), (5, 2), (6, 1), (7, 6), (8, 5)]], ![[[129]], [[144]], [[36], [17, 36]], [[260]]]⟩
def k37 : Cache := ![(recBits% 11 0x345e8b515a2942283d065a8b4968aac552aa14728c514a1d431e43c6788f09e02d65a4b414e29a530a494728c2e05b8b616a2b4560aa1522a0538a60d0198328640bc1742e05a0b21602b84007e0f41e0310600b8110210400780e81c03404c09011),(recBits% 11 0x345a8ad14a1141e82ad25a0ab1552a951ca314528950ea19429e43c6780b616b2d45a4a694c296528a494828c5145b8b51682b8568ab1542a4540a614a1a0338640bc1742e05a0b21602b84007e0f81883005e0b81102104007c0f01d03806c0d0190260440800f),(recBits% 11 0x68bd16a2b42283d06a0ab5169ad0558aad5528e51aa3145a8a512a21432853c8788f09e02d85acb414e29a530a514929051ca31451702d8570ab1542a4538a60d019c3285e0ba16c2c0560aa1001f83e0620c01782d0440841001f03a06c0d0130240440800f),(recBits% 11 0x345e8ad08a0f41a82ad45a4b45682aa552aa14728c516a2944a8750c790f19e02d85acb494e29a52ca5149290518a28b816e2d8570ad1582a0538a50d019c330650ba1702d85a0b21602b8550800fc1f03d0620c01782e05a0881082003e0740d81a0260480800f)]
theorem table37 : correct roots z37.1 d37 k37 = true := by decide +kernel
theorem single37 : fast roots z37.1 z37.2 d37 k37 1 = true := by decide +kernel
def q37 := quick z37.1 z37.2 d37 k37 2
theorem step37_0 : (pairRows.take 40).all q37 = true := by decide +kernel
theorem step37_1 : ((pairRows.drop 40).take 40).all q37 = true := by decide +kernel
theorem step37_2 : ((pairRows.drop 40).drop 40).all q37 = true := by decide +kernel
theorem double37 : fast roots z37.1 z37.2 d37 k37 2 = true := by
  change pairRows.all q37 = true
  apply joinRows 40 step37_0
  apply joinRows 40 step37_1
  exact step37_2

theorem tray37 : OddFour.Cells.check roots z37.1 z37.2 d37 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table37 single37 double37
theorem pass37 : certifyFull roots z37.1 z37.2 d37 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray37,by decide +kernel⟩
theorem ready37 : readyFull (base roots) (OddTwo.Small.colour z37.1) z37.2 := wordFull lab tri pass37
def z38 : ℕ × Shade := ((recBits% 11 0xd41a810aa14c2882101a02b114849051122041282102182214424831041c02484888a11021c290510a012c2283304c0680a814), 3)
def d38 : Data := ⟨![[(1, 2), (2, 0), (3, 6), (7, 7), (8, 4)], [(1, 1), (4, 5), (5, 7), (6, 8), (8, 2)], [(3, 2), (4, 0), (6, 7), (7, 4), (8, 8)], [(0, 7), (4, 4), (5, 2), (7, 8), (8, 5)]], ![[[6], [6, 136], [6, 144]], [[18], [34]], [[72]], [[17], [33], [17, 136]]]⟩
def k38 : Cache := ![(recBits% 11 0x1a2f45a8a508a0d4156a2d15a0ab154aa851ca3145a8950ea19429e33c4784f016c2d65a0a714d296524a414728c5145c0b71682b8568ac1562a4540a714c294340660c81782e85c0b61642c0570ac1001f83c0600b8168210400740e01b03204c09011),(recBits% 11 0x345e8b515a1141e835055a8b4d692d0558aad552a851ca354628b512a2143a863c8784f016c2d45a4b414e29852ca494728a2e05b8b51682b8568a914c294340670c81782e0580ae1542003e07a0f01883005e0b8168220420800f81d03806c0d01902604808810),(recBits% 11 0xd17a2d4568a508a0f41a82ad45a4b41562aa552a394628b514a2543a8650a790f09e02d85aca714d296528a494828c5145c0b716c2d45a0ae15a2b0558aa15029c530a50d019c3205d0b81682c8580ae0fc1f03d0620bc1702204007c0f01d03806c0d0190260480880f),(recBits% 11 0x1a2f45a8ad14a1141e832d45a4b41552a9550a394628b514a2543a863c878cf016c2d65a8b496829c534a614b294520a39461702dc5a8b415a2ac550a914c1a0338660bc1702d0590b01001f03d0780c41802f0440841001e03a0700d81a02604808810)]
theorem table38 : correct roots z38.1 d38 k38 = true := by decide +kernel
theorem single38 : fast roots z38.1 z38.2 d38 k38 1 = true := by decide +kernel
def q38 := quick z38.1 z38.2 d38 k38 2
theorem step38_0 : (pairRows.take 40).all q38 = true := by decide +kernel
theorem step38_1 : ((pairRows.drop 40).take 40).all q38 = true := by decide +kernel
theorem step38_2 : ((pairRows.drop 40).drop 40).all q38 = true := by decide +kernel
theorem double38 : fast roots z38.1 z38.2 d38 k38 2 = true := by
  change pairRows.all q38 = true
  apply joinRows 40 step38_0
  apply joinRows 40 step38_1
  exact step38_2

theorem tray38 : OddFour.Cells.check roots z38.1 z38.2 d38 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table38 single38 double38
theorem pass38 : certifyFull roots z38.1 z38.2 d38 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray38,by decide +kernel⟩
theorem ready38 : readyFull (base roots) (OddTwo.Small.colour z38.1) z38.2 := wordFull lab tri pass38
def z39 : ℕ × Shade := ((recBits% 11 0x3a0ea154185104603404624c458822141482502181212420838e21c0228428840a4124230450880c4180260340600b015), 6)
def d39 : Data := ⟨![[(1, 7), (3, 8), (4, 3), (6, 5), (7, 4)], [(1, 8), (4, 1), (6, 4), (7, 3), (8, 7)], [(2, 1), (4, 8), (5, 7), (7, 5), (8, 3)], [(0, 2), (2, 8), (3, 7), (5, 1), (8, 4)]], ![[[66], [9, 66], [66, 136]], [[66], [17, 66]], [], [[9], [260], [9, 36]]]⟩
def k39 : Cache := ![(recBits% 11 0xd18a2f45a8ad14a1341e835055a6b45682ab554aa146a8c516a2143a8650a790f11e13c05b0b516829c52ca494728a2e05b8b616a2d0568ac1562a4540a614a19c328640bc1742d8590b01582003f0780c01782d0440800f81d03806c0d01902604808810),(recBits% 11 0x1a2f45a8ad14a1141e835055a8b49682ac554aa55428e518a2d44a8750a790f19e13c05b0b59692d0538a59492905185c0b716c2d45a0ae15a2ac548a714c294340670c81782e85c0b015c2a84007c0f41e0310600b8168220420800f81d03806c0d01902604808810),(recBits% 11 0xd17a2d45683d06a0ab51692d0558aa954aa851ca3145a8a512a1d431e43c6784f016c2d65a8b496829a530a594a292520a39451702dc5a8ae15a2ac550a814c294340670cc1782e85c0b41642c05507e0f81e8310600bc1702d0440800f81d03806c0d0130240440800f),(recBits% 11 0x345e8b508a0f4196a2d35a4b45682ac556aa54728d518a2d4528950ea18f21e23c25b0b59692d0538a694c296528a494828e2e05b0b41582ac550a914e298338660c81782e85c0b61642c0560800fc1e03005c0881082003c0740e01b02604808810)]
theorem table39 : correct roots z39.1 d39 k39 = true := by decide +kernel
theorem single39 : fast roots z39.1 z39.2 d39 k39 1 = true := by decide +kernel
def q39 := quick z39.1 z39.2 d39 k39 2
theorem step39_0 : (pairRows.take 40).all q39 = true := by decide +kernel
theorem step39_1 : ((pairRows.drop 40).take 40).all q39 = true := by decide +kernel
theorem step39_2 : ((pairRows.drop 40).drop 40).all q39 = true := by decide +kernel
theorem double39 : fast roots z39.1 z39.2 d39 k39 2 = true := by
  change pairRows.all q39 = true
  apply joinRows 40 step39_0
  apply joinRows 40 step39_1
  exact step39_2

theorem tray39 : OddFour.Cells.check roots z39.1 z39.2 d39 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table39 single39 double39
theorem pass39 : certifyFull roots z39.1 z39.2 d39 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray39,by decide +kernel⟩
theorem ready39 : readyFull (base roots) (OddTwo.Small.colour z39.1) z39.2 := wordFull lab tri pass39
def batch : Palette := [z36, z37, z38, z39]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready36
  · exact ready37
  · exact ready38
  · exact ready39
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B36


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B40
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

def z40 : ℕ × Shade := ((recBits% 11 0xe818550a20941182101a02b1162090d1122140c810c11802444849010820e38849091116140248450880cc1201a02a0380680c), 0)
def d40 : Data := ⟨![[(1, 3), (4, 6), (5, 1), (7, 7), (8, 4)], [(2, 5), (3, 2), (6, 6), (7, 1), (8, 3)], [(0, 4), (4, 7), (5, 3), (6, 2), (8, 8)], [(1, 6), (3, 3), (4, 5), (5, 7), (7, 4)]], ![[], [[136], [136, 260]], [[17], [65]], [[136], [96, 136]]]⟩
def k40 : Cache := ![(recBits% 11 0x68b515a2942283d055a8b49682ac554aa14728c516a2543a8650a790f19e13c05b0b51692d0538a694b292520a394628a2e05b8b415c2b4558a9150298528680ce1902f05d0b81642c0570800fc1f03d0780c41802e05a0841001f03a0700d81a03204c08810),(recBits% 11 0x68bd16a2b422835055a8b4968ad0558aa14728c516a2944a8750c790f19e12d85acb414e296528a494828c5145c0b716a2b8568ac1562a8548a814e298528680cc1942f05d0b81682c0570ac1542003f07c0c41782d0440841001f03a0700d8130240440800f),(recBits% 11 0x1a2f45a8a508a0f41969ad25a0ab155aaa552aa14728d518a2d45289510a1d431e43c2780b616a2d0538a614b29451ca30b816e2d45a0ad1562a8548a814c1a0338660c81782e05a0b21601f83e07a0f01883005e0b81102104007c0e81b03404c09011),(recBits% 11 0xd18a2d4568a509a1141e832d35a2b4155aaa51aa3145a8850ca14f21e13c05b0b516829c534a614b292520a394628a2e05b0b515c2b0558a914e298528680ce1943205e0ba16c2c8580aa1001f83e0780c41802f05a0841001f03a0700d81a03204c08810)]
theorem table40 : correct roots z40.1 d40 k40 = true := by decide +kernel
theorem single40 : fast roots z40.1 z40.2 d40 k40 1 = true := by decide +kernel
def q40 := quick z40.1 z40.2 d40 k40 2
theorem step40_0 : (pairRows.take 40).all q40 = true := by decide +kernel
theorem step40_1 : ((pairRows.drop 40).take 40).all q40 = true := by decide +kernel
theorem step40_2 : ((pairRows.drop 40).drop 40).all q40 = true := by decide +kernel
theorem double40 : fast roots z40.1 z40.2 d40 k40 2 = true := by
  change pairRows.all q40 = true
  apply joinRows 40 step40_0
  apply joinRows 40 step40_1
  exact step40_2

theorem tray40 : OddFour.Cells.check roots z40.1 z40.2 d40 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table40 single40 double40
theorem pass40 : certifyFull roots z40.1 z40.2 d40 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray40,by decide +kernel⟩
theorem ready40 : readyFull (base roots) (OddTwo.Small.colour z40.1) z40.2 := wordFull lab tri pass40
def z41 : ℕ × Shade := ((recBits% 11 0x741681a850aa14c2880b011893104829011120640a810c11813004849010920c414708931101482884b0880c0138190300580700c), 7)
def d41 : Data := ⟨![[(3, 0), (4, 5), (5, 4), (7, 2), (8, 1)], [(2, 2), (3, 5), (4, 0), (5, 3), (8, 8)], [(1, 6), (5, 5), (6, 1), (7, 8), (8, 2)], [(1, 4), (3, 6), (6, 0), (7, 1), (8, 5)]], ![[[136], [17, 136]], [[36], [260], [72, 260]], [[34], [66], [36, 66]], [[130], [136], [136, 260]]]⟩
def k41 : Cache := ![(recBits% 11 0xd17a2d45684507a0d4156a2d25a0ab154a8e518a2d44a8750ca14f21e33c2780b616b2d45a4a714c296528a494828e518a28b816e2d45a0ad1562a8548a814c1a0338660c81782e85c0b41602b85507e0f81e8310600bc170220420800f81e03a0700d0190260480880f),(recBits% 11 0xd17a2b41e835055a8b45682ac556aa95428e51aa2d45289510a1d432853c8788f09e02d85a8b414e29a530a594929051ca314516c2d4570ac1562a8548a614a1a0338650ba16c2d0590b01582a84007e0f81802f05a0881001f03a0700d81a0260480880f),(recBits% 11 0x345e8b515a2942283d06a0ab51692d15a0ab1552a9550a394628b512a1d432853c878cf016c2d65a4b414d296524a41461702d85a0ae15a2a4540a714a1a0338660ca1782e05b0b21602b0550800fc1e83c0620bc1702d0440841001f03a0700d81a03204c09011),(recBits% 11 0x68bd15a2942283d06a0ab51692d15a0ab15528e516a2543a8650a790f19e13c05b0b596829c534a59492905145c0b716c2d45a0ae1582ac548a814c294340670cc1902f05d0b816c2c8570ac1542003e0780c41802f05a0881082003e0740e01b03404808810)]
theorem table41 : correct roots z41.1 d41 k41 = true := by decide +kernel
theorem single41 : fast roots z41.1 z41.2 d41 k41 1 = true := by decide +kernel
def q41 := quick z41.1 z41.2 d41 k41 2
theorem step41_0 : (pairRows.take 40).all q41 = true := by decide +kernel
theorem step41_1 : ((pairRows.drop 40).take 40).all q41 = true := by decide +kernel
theorem step41_2 : ((pairRows.drop 40).drop 40).all q41 = true := by decide +kernel
theorem double41 : fast roots z41.1 z41.2 d41 k41 2 = true := by
  change pairRows.all q41 = true
  apply joinRows 40 step41_0
  apply joinRows 40 step41_1
  exact step41_2

theorem tray41 : OddFour.Cells.check roots z41.1 z41.2 d41 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table41 single41 double41
theorem pass41 : certifyFull roots z41.1 z41.2 d41 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray41,by decide +kernel⟩
theorem ready41 : readyFull (base roots) (OddTwo.Small.colour z41.1) z41.2 := wordFull lab tri pass41
def batch : Palette := [z40, z41]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ready40
  · exact ready41
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B40
