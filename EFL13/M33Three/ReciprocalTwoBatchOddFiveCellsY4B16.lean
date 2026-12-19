module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y4.B16
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [28, 224, 304, 321, 386]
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

def z16 : ℕ × Shade := ((recBits% 11 0x3412614c198108609411704e0521240442881082062825009112124042451891112220430840e412c2282804c0940d01802e0380680c), 7)
def d16 : Data := ⟨![[(3, 0), (4, 6), (6, 8), (7, 2), (8, 4)], [(1, 4), (4, 1), (5, 0), (6, 5), (8, 3)], [(1, 6), (3, 5), (4, 0), (5, 4), (8, 8)], [(2, 3), (5, 1), (6, 4), (7, 8), (8, 5)]], ![[[264], [18, 264], [80, 264]], [[34], [80], [34, 144]], [[18], [40], [18, 33]], [[132]]]⟩
def k16 : Cache := ![(recBits% 11 0x695529a2f45a8a2d45a4b41562aa552a614b295528a1d4328532864cc816c2d65a4ac1572aa538a594a19832c648b816c2d45a0ae15a2b0558aa1522a0538a614a1782e85a0b215c2a83606a0d0198310600bc1102104007c0f01d0380680c8130240440800f),(recBits% 11 0x34ae95529a5145e8b515a28b51692d0556aa954aa8530a5d4b294512a2143a86324640b616a2d25a0ac1552a8538a614b19832c648c81702dc5a8b415a2ac548a614a1782e85c0b21602b85506c0d41a0310600bc1702d0440800f81d03806c0d01902604808810),(recBits% 11 0xd2ba554a28bd16a2ab5169ad0558aad552a8530a5d4b295528a2543a8650a650c99913205b0b596a2d0560ab9552a8538a694c296328640b816c2d45a0ae1582ac548a714a1742d8590b01582a83606a0d01883005e0881082003806c0d01902604808810),(recBits% 11 0xd2ba554a694517a2d455692d15a0ab1552a9530a5944a8650a650c99912d85acb49682b055caa94e29a52ca50cc1943205c0b716c2b8568ac15029c5285e0b816c2d0590b015c2b05506c0d41a0320620c01782e05a0841001f03a06c0d0130240440800f)]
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
def z17 : ℕ × Shade := ((recBits% 11 0x1c1582683cc29810860938048488d0921142081502122224440849081442844488610a210388700941242404405006c0a80e), 3)
def d17 : Data := ⟨![[(0, 5), (2, 6), (4, 2), (5, 8), (8, 0)], [(2, 1), (4, 8), (5, 4), (6, 6), (8, 7)], [(1, 5), (3, 7), (4, 6), (6, 2), (7, 0)], [(0, 6), (3, 5), (6, 7), (7, 2), (8, 1)]], ![[[5], [36], [17, 36]], [[260], [80, 260]], [[18], [80], [10, 80]], [[264], [33, 264]]]⟩
def k17 : Cache := ![(recBits% 11 0xd2ba534a28bd16a28b5169ad15a0ab1552a9550a614ba96528a254428750c64cc89902d85acb51692d0560ab95629c534a614b294330650c816c2d0570ab1542a4538a60bc1742d85a0b21602b03606a0d0198320600bc170220400780e81c02604808810),(recBits% 11 0xd2ba554a694517a2ab5169ad0558aad552a852ea594aa89510a1d43285328648c816c2d25a0ac1562aa538a614b294330648c81702dc5a8ae15a2ac550a814c2942e85c0b41642c05706c0d41a0330620c01782e05a0881082003a0700d81a0260480800f),(recBits% 11 0x69652aa514628bd16a2b45169ad15a0aad552a852ea594a28850ea19429913205b0b51682b0558aa94e29852c660cb1902dc5b0b51682b8560ab1522a0538a50bc1742c8580ac1541b0350680c01782d0440841001f03a06c0d01902604808810),(recBits% 11 0xd2aa5145e8b515a28b51692d15a0ab1552a8530a554a28950ea18ca193322640b616b2d0560ab95429c534a594a19832c650b816e2d85a8b415c2b0558aa1522a05305e0ba16c2d0580ae1581a8340640c41802f0440841001f03c0740d81a02604808810)]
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
def z18 : ℕ × Shade := ((recBits% 11 0x3826824c384508610412822e09c0b8048490111a122845049091122042851091110218420490901181502904a0900d01802c0540a00f), 3)
def d18 : Data := ⟨![[(2, 1), (3, 5), (4, 7), (5, 6), (6, 0)], [(0, 2), (1, 7), (5, 0), (7, 6), (8, 4)], [(1, 0), (3, 1), (4, 2), (6, 8), (8, 5)], [(0, 6), (2, 8), (4, 1), (6, 5), (8, 0)]], ![[[80], [6, 80]], [[129], [66, 129], [129, 264]], [[72], [6, 72]], [[80], [260], [144, 260]]]⟩
def k18 : Cache := ![(recBits% 11 0x34b295d28a3145a8aad45a6b41562ab554aa14c29752ca554428750ca14c89902d65a8b41572ac554a694c296528660ca1902e05b0b515c2b0558a914e2942f05d0b61682c8580ac1541b0340640c41802f05a0881082003a0700d0130240440800f),(recBits% 11 0x34ae95528a2d4568a2d45a4b45682ac554aa55429652aa5144a86328648c89902d85acb51692b055cab1552a8534a614a196324640b816e2d4570ad1542a4540a60bc1742e05a0b015c2b0360680c81883005e0b8110210400780e81c03604c09011),(recBits% 11 0x695d2aa5145e8b515a28b4d68ad0558aa95429852ea594aa94512a2143a86328644c816c2d0560ab1552a8538a614b19832c650c81702dc5a8b415c2b4560a814e2985285e0ba16c2c8580ac1541b0350680c41802f05a0841001f03a0700d81a03204c08810),(recBits% 11 0xd2ba554a694517a2cb5168ad0558aad552a8530a5d4b294510a1d431943225b0b51692d0560ab15429c530a594a19832c650c91902e05b8b61682b8568ab1542a4538a60bc1742d85a0b21602b03606a0d0198310600bc170220400780e81c03604c09011)]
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
def z19 : ℕ × Shade := ((recBits% 11 0x70450784308209411704e052122342484102a04282488849081402444808a10c210390710e0128240440520981281b02a0380680c), 1)
def d19 : Data := ⟨![[(1, 6), (3, 0), (5, 2), (6, 7), (8, 5)], [(1, 0), (3, 5), (4, 6), (5, 7), (8, 4)], [(0, 0), (2, 4), (5, 8), (7, 7), (8, 2)], [(0, 4), (4, 8), (6, 5), (7, 2), (8, 7)]], ![[[10]], [[18], [34], [9, 34]], [[5], [5, 136]], [[80], [144], [3, 80]]]⟩
def k19 : Cache := ![(recBits% 11 0xd2ba554a28bd16a2ab5169ad25a2b41562ab554aa14ba9652aa5144a8850ea1942994322640b616a2d0560ab15429c530a58cc1963205c0b716a2d0570ad1562a0530a50ba1702d8590b015c2b05506c0d41883005e0881082003e0740e01a03204c08810),(recBits% 11 0xd2ba554a28bd15a28b4d68ad0558aad552a8530a5d4b294512a2143a8650a650c99913205acb51682b055cab15529c534a614b198328640b816c2d45a0ac1562a4538a50bc1742c8580ac1541b0350680c41802d0440841001f03a0700d81a03204c08810),(recBits% 11 0xd2ba554a694517a2d4516a2d25a0ab154aa8530a594a28950ea18c9992322640b616b2d45a0ac1572ac538a694c296528660cb1923205c0b71682b8568aa1522a05305e0ba1702d85a0b21602b85606a0d0198320620c01782e0440840f01c03604c08810),(recBits% 11 0xd2ba554a694517a2d4568a2d45a4ab1552a8530a554a28950ea18ca1902d85acb49582ae554aa14e29a52ca50cc196328648c81702dc5b0b51682b8568ac1562a4540a60bc1742d0590b015c1b0340660c81883005e0b8110210400780e81b03404808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y4.B16
