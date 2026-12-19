module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y10.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [131, 224, 296, 336, 388]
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

def z0 : ℕ × Shade := ((recBits% 11 0xe12c23842a1c0a8110160238270090920a2041a48490112222428820c1126224440860c4144280460880c41502905009812818), 5)
def d0 : Data := ⟨![[(2, 4), (5, 7), (6, 2), (7, 8), (8, 6)], [(0, 8), (1, 6), (6, 7), (7, 0), (8, 1)], [(1, 8), (4, 7), (5, 6), (7, 4), (8, 2)], [(0, 7), (4, 1), (6, 0), (7, 3), (8, 4)]], ![[[36], [68]], [[65], [18, 65], [65, 144]], [[48], [144], [48, 66]], [[65], [257], [18, 257]]]⟩
def k0 : Cache := ![(recBits% 11 0xd0da1942e85508a0f41a82ad25a2b41562aa552aa0b616b2d25a0ab95529c534a5949290518a28f41e63c05c0b615c2b4560aa1522a05387c0f61e83c8680ce1983285e0ba1702d85a0b21602b8560aa1001f83d06c0d41a0320600bc1702d0440841001f03a0700d81a),(recBits% 11 0x34368650aa1141e832d45a4b41552a95505b0b59692d0560ab95429c534a514828c3d0798f21e23c05c0b716c2d4570ad1582a8548a814e2983e07b0f41e43c0680ce198328640bc1702d0590b015c2b04007e0f81e83c06c0d4190310600bc1082003c0740d81a),(recBits% 11 0x34368650ba1141e835055a8b41562aa552aa0b616b2d45a4b41582ae554aa14e29852ca494828e518a28f31e02e05b8b515c2b4558a914c2943e07a0f01a0338660c81782e85c0b21602b85507e0f81e83c06c0d41a0310600b8168220420800f81d03806c0d019),(recBits% 11 0x1a1b43285d0aa0f4196a2d25a0ab1552a82d85a4b41582ae554aa14d296528a49481e83cc790f01702dc5b0b51682b8560ab1542a0538a60f61e83c0680cc1902f05d0b41642c0570800fc1f03d0780d81a8340660c41802f05c0881082003c0740e01a)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x1c2750aa0ca1813022033817009091020e41a8309112022042861892120220430850a41442804a0901101903105609412015), 1)
def d1 : Data := ⟨![[(1, 6), (5, 4), (6, 2), (7, 5), (8, 7)], [(4, 3), (5, 7), (6, 8), (7, 0), (8, 5)], [(0, 8), (2, 4), (3, 7), (5, 0), (7, 2)], [(3, 4), (4, 2), (6, 7), (7, 6), (8, 0)]], ![[[66]], [[48]], [[5], [5, 24]], [[24], [144], [65, 144]]]⟩
def k1 : Cache := ![(recBits% 11 0xd0da1942e84507a0ab51692d0558aa954aa82d85a4b41582ae554aa14e29a524a414628a3d0798f21e02e05b0b415c2b4560a915029c3e07b0f41e43c0670cc1943205e0b816c2c8580ae1582a84007e0f81e83606a0d0198310600bc1702d0440841001f03a0700d019),(recBits% 11 0x1a1b43285d08a0f41a82ad45a4b45562aa552aa0b59692d0560ab9552a8538a694b294524a31451e83cc5b8b61682b8568ac1542a4540a714a1f03d0790d019c3305d0b816c2c8580ae1582003f07c0f41e03606a0cc190310600bc1702204007c0f01d03806c0d019),(recBits% 11 0x343a86d0ca1742a84d08a0eb4d692d0556aa55416c2d65a4b41582ae558aa14e29a530a514928e5187a0f21e22e05b0b415c2b0558aa15229c5307c0f21e0340670c81782e85c0b61682c8580ae1582003f0780d81a8330620c0170220400780e01b),(recBits% 11 0x34368650ba1542283d065a8b49562aa5525b0b59692b055caa95429c534a594828c5147a0f31e43c05c0b716c2d45a0ae15a2b0558aa15229c530a50f61e8340670c81782e85c0b41642c0570aa1001f03d06c0d41a0330620c01782e0420800f81e03a0700d819)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x384b0854294702202b8170090920a202424488890b20c4106008a112220430620c21802984908a1101902a050098128190300580a814), 1)
def d2 : Data := ⟨![[(3, 0), (5, 5), (6, 7), (7, 2), (8, 6)], [(2, 2), (5, 6), (6, 0), (7, 4), (8, 7)], [(0, 8), (1, 6), (4, 5), (7, 7), (8, 0)], [(1, 4), (4, 0), (5, 2), (7, 8), (8, 3)]], ![[[72]], [[36], [68]], [[144], [144, 257]], [[18]]]⟩
def k2 : Cache := ![(recBits% 11 0x34368650ba1541e835055a4b45682ac554aa4b61692ae554aa14e29a52ca51492905147a0f31e43c05c0b716c2b8568aa1522a0538a50f81ec3c8680ce198328640bc1702d85a0b21602b8560aa1001f83e07a0d81a8340600bc170220420800f81e03a0700d019),(recBits% 11 0x34368650ba1542283d065a8b49682ac554aa55416c2d65a4ac15729c534a594a292520a31451e83cc790f01702dc568ac1542a4538a50f61e83c8780d019c330650bc1742e05b0b21602b8560aa1001f03d06c0d41a0330640c41802f05a0881082003e0700d81a),(recBits% 11 0x1a1b43285508a0f4196a2d0558aa954aa82d85acb51692d0560ab9562a8538a694c292520a30f41e63c4780b716c2d45a0ae1582a8548a814e2983e0790f01a0338650bc1742d0590b01582003f07c0f41e03606a0c81883005e0881082003c0740d81a),(recBits% 11 0x34368650ba1141a82ad45a4b41562aa552aa0b616b2d25a0ac1572ac554aa14e29852ca494828e518a28f41e63c05c0b71682b8568ab1522a05307c0f61e83c0680cc1902f05d0b015c2a84007e0f81e83606a0d0198310600bc1702d0420800f81d03806c0d019)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x1c2350a50ca081701a02c0470090920a4044488489110214424841051843004488610a18c29051090114220320620c01502804c0640c017), 7)
def d3 : Data := ⟨![[(1, 6), (2, 4), (4, 2), (7, 8), (8, 5)], [(0, 1), (3, 2), (5, 4), (6, 8), (7, 3)], [(0, 5), (3, 1), (5, 8), (7, 4), (8, 0)], [(1, 4), (4, 0), (6, 3), (7, 5), (8, 1)]], ![[[20], [258], [20, 258]], [[9], [65]], [[9], [9, 36], [9, 258]], [[18], [18, 68]]]⟩
def k3 : Cache := ![(recBits% 11 0x343285d08a0f41a82ad45a2b41562aa5525b0b596a2d25a0ab9562a8538a694c296524a414628a3cc788f01702dc5b0b415c2b4558a915029c5307c0f21e0340670bc1742d8590b01582a84007e0f81e0350680cc1883005e0b4110210400740d819),(recBits% 11 0x68750ca1742a84d08a0f41969ad25a2b4155aaa5505b0b51682b0558aa95429c530a594a29251c7a0f31e23c05c0b716a2d0570ad1542a4540a60f81e83c0680ce198328640bc1742e05b0b015c2b04007e0f81e03606a0d0190310600841001f03c0740d81a),(recBits% 11 0x343685d0aa1141e832d45a4b45682ac554aa0b596a2d0560ab9562aa538a694c296528a494828e5187a0f31e22dc5a8b415c2b4558aa1522a05307c0f61e0340670cc1943205e0ba1702d0590b015c2b04007e0f81e03606a0d01882f0440841001f03c0740e01a),(recBits% 11 0x1a1b43285d08a0f41a82ad45a4b41562aa552aa0b616b2d0560aa95429c534a5949290518a28f41e43c05c0b716c2d0570ad1582ac548a814e2985287c0f61e83c0680ce1983205d0b81642c0550800fc1f03d0780d81a0330620c01782e0440840f81d03806c0d019)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y10.B0
