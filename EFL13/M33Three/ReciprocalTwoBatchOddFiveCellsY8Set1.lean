module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y8.B16
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [84, 168, 304, 321, 386]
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

def z16 : ℕ × Shade := ((recBits% 11 0x705506a0b412614c184508208b0354290920a4042484102a0430448084908122240440870c412c2283304c0940d0190300500700c), 2)
def d16 : Data := ⟨![[(0, 4), (5, 7), (6, 5), (7, 6), (8, 0)], [(3, 7), (4, 1), (5, 5), (6, 6), (8, 8)], [(2, 6), (4, 5), (5, 0), (7, 1), (8, 3)], [(1, 6), (2, 4), (4, 3), (7, 0), (8, 1)]], ![[[96]], [[72], [264], [33, 72]], [[36], [132], [36, 144]], []]⟩
def k16 : Cache := ![(recBits% 11 0x1a574a694517a2d4568a3c4782f016a2d25a0a614aa94512a1d431e43c65b0b59692d0538a694b2942e05b8b61682b8568ac1542a4540a70f81ec3d0790bc1742e05b0b41642c0570ac1001f83e07a0f01a8340660c81882f05c0881082003c0740e01b03404c09010),(recBits% 11 0x1a574a68bd16a2b451e13c1780b5169ad2530a5d4aa94512a2143a8650a790f09e02d85a8a714c2965285c0b716a2d0570ad1542a0530a50f81ec3d05d0b81682c8580ae1541f83e07a0d81a8340660c41782e0440841001f03a0700d8190260480800f),(recBits% 11 0x695d2aa5145e8b515788f09e0bc05a8b496829852ca1d432853c878cf09e02d85a8b496829a530a594a16e2d4570ab1542a4540a614a1f03d87a0f01782e85c0b41642c0570aa1001f83e07a0d81a8330640c41802f05c0881082003e0740d81a0260480880f),(recBits% 11 0xd2ba554a694517a2d451e23c2782f016a2d15a0a614b294512a19429e43c6788f016b2d45a4b414e29a52c5c0b71682b4560ab1522a0538a614a1f03d8780bc1742d8590b01582a84007e0f81e0360680cc1883005e0b8110210400700d81902604808810)]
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
def z17 : ℕ × Shade := ((recBits% 11 0x1c1141a614c084308209b02602c0121241424841039832a25409090a210248488901142103104908c114220300540a41402604a0680c815), 5)
def d17 : Data := ⟨![[(1, 3), (3, 8), (4, 0), (6, 1), (8, 6)], [(1, 8), (5, 2), (6, 6), (7, 4), (8, 0)], [(0, 3), (4, 8), (5, 6), (6, 0), (8, 2)], [(2, 4), (4, 1), (5, 3), (7, 2), (8, 7)]], ![[[264]], [[34], [96]], [[96], [5, 96], [96, 264]], [[36], [18, 36], [36, 144]]]⟩
def k17 : Cache := ![(recBits% 11 0xd2ba5545e8b514788f09e0bc05a6b456829852ea594aa94512a2143a853c8788f016c2d45a0a714c2962e05b8b616a2d0570ad1582ac548a714c2943e07b0f01782e85b0b21602b0550800f81e03606a0d01802f05a0841001f03a0700d81a03204c09010),(recBits% 11 0xd2ba554a694517a2d455e23c1780b5168ad0530a594aa94512a1d431e43c65b0b596829c534a58b816e2d85a0ae1582a4540a714a1f03d0790f01782e85c0b21602b8560aa1001f83e07a0f01b0350680cc1883005c0b41102103e0740e01b03204808810),(recBits% 11 0x695d2aa5345e8b514788f09e0bc05a8b4d6829852ea594aa94512a21439e43c05a8b496829c530a594a1702dc5a8b415c2b4558aa1522a05307c0f61e83c05d0b81682c8580ae1001f83e07a0f01b0350680cc190310600b81102103e0780e01b03404c08810),(recBits% 11 0xd2ba534a28bd16a2af09e0bc05a8b496829852ca5544a8750ca14f21e33c2780b616a2d25a0a714d29852ca50b716a2b8568ab1522a05287c0f61e82f05c0b41602b8550800fc1f0350680cc190310600bc1702d0440841001f03a06c0d0130240440800f)]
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
def z18 : ℕ × Shade := ((recBits% 11 0x1a0930a1142184104d81300544a8521a1242284102982302600a89502464288489111422043861090118220300520a00d01602a0380680c), 7)
def d18 : Data := ⟨![[(2, 0), (5, 1), (6, 4), (7, 3), (8, 5)], [(0, 3), (2, 5), (3, 4), (7, 1), (8, 6)], [(0, 4), (4, 6), (5, 0), (6, 2), (8, 3)], [(3, 5), (4, 0), (5, 3), (7, 4), (8, 2)]], ![[[192], [12, 192], [36, 192]], [[5], [12]], [], [[24]]]⟩
def k18 : Cache := ![(recBits% 11 0xd2ba554a694517a2d455e0bc05a8b4968ad0530a594aa8950ea19429e43c6780b616b2d25a0a714d2965285c0b716c2b4560aa1522a0538a50f81ec3d0790f01782e85c0b41602b8560aa1001f83e06c0d0198320620c01782e0440840f81d03806c0d0130240440800f),(recBits% 11 0x1a574a694517a2d451e23c2780b51692d15a0a614b294512a1d431e43c6788f09e02d85acb496829a530a594a1702dc5b0b415c2b4560aa1522a0538a60f81ec3c8780bc1702d85a0b21602b8400780d81a8330620c0170220420780e01b02604808810),(recBits% 11 0xd2ba554a694517a2d4568a3c4784f05e02d45a6b496829852ea594aa94512a1d431e43c2780b616a2d25a0a714c2942e05a8b415c2b4558aa1522a05307c0f41e02f05d0b81682c8580ae1001f83e07a0f01a8340660c81883005c0881082003e0740e01b02604808810),(recBits% 11 0x1a574aa94d17a2d4568a3c4784f056a2d25a0a614b295528a1d432853c878cf09e02d85acb516929c534a614b2942dc5a8b415c2b4558a91502985287b0f41782e85c0b41642c0570800fc1f03d06c0d4198310600bc1102003e0780e81c0360680c8130240440800f)]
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
def z19 : ℕ × Shade := ((recBits% 11 0x704506a0b4121142082304180aa2484901039832a4544909202144204888911021842061094124240440640c41802a05206c0b00d), 2)
def d19 : Data := ⟨![[(1, 0), (2, 1), (4, 4), (5, 7), (7, 6)], [(1, 4), (4, 3), (5, 1), (6, 0), (8, 6)], [(0, 3), (3, 1), (5, 6), (7, 7), (8, 8)], [(0, 6), (3, 8), (6, 1), (7, 3), (8, 4)]], ![[[18], [132], [18, 132]], [[34]], [[129], [10, 129]], [[72], [129], [5, 72]]]⟩
def k19 : Cache := ![(recBits% 11 0x69652ba554a694518a2f45a8a3c3784f05e02d35a2b414ba96510a1d432853c8788f09e02d85acb51692d0538a694c2962e05b0b415c2b0558a914e2985287c0f61e43c05e0b61642c0550800f81e0350680cc1883005e0b8110210400740e01902604808810),(recBits% 11 0xd2ba554a694517a2d451e23c2782f016a2d35a4b414c29652aa5144a8850ea19429e43c2780b616a2d0538a614b1702dc5a8b415c2b4548a814c2943e07b0f41e02f05d0b81642c0550800fc1f03d0780d41a0330620bc1702d0440841001f03a0700d81a02604808810),(recBits% 11 0xd2ba554a28bd16a2af11e13c1780b51692d15a0a614b295528a1d431e33c2780b616b2d4538a694c2965285c0b716a2d0570ad1562a4540a60f81ec3d0780bc1702d85a0b21602b84007c0f01b0350640c41802f0420800f81e03a0700d81a02604808810),(recBits% 11 0x695d2aa5145a8ad14788f05e02d45a4b456829852ca554a28950e790f19e02d85a0a714d2965285c0b716c2d45a0ae1582ac550a915029c5307c0f61e83c05e0ba1702d85a0b21602b04007e0f81e03606a0d01883005e0881082003c0700d81a02604808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y8.B16


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y8.B20
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [84, 168, 304, 321, 386]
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

def z20 : ℕ × Shade := ((recBits% 11 0x382b04e08a0d41261c2184104a08b01600a895021240c814c11812a248085891120228310610c0128248440520980c01602a0500680c), 1)
def d20 : Data := ⟨![[(3, 8), (4, 5), (6, 4), (7, 2), (8, 0)], [(0, 2), (1, 0), (2, 5), (6, 7), (8, 4)], [(3, 6), (4, 4), (5, 7), (7, 8), (8, 2)], [(1, 5), (2, 8), (4, 3), (5, 2), (6, 0)]], ![[[144], [9, 144], [66, 144]], [[5], [5, 34]], [[24]], [[36], [66], [36, 66]]]⟩
def k20 : Cache := ![(recBits% 11 0xd2ba554a68bd16a2b451e23c1780b496829852aa5144a8750ca14f21e33c2780b616b2d2538a694b1702dc5b0b51682b8568ab1542a0538a614a1f03d87a0bc1742e05a0b21602b85507e0f81e8360680cc1883005c0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0x1a574aa94d28a2f4568a3c4784f05e02d45a6b496829752aa5144a8850ea18f21e23c2780b616a2d25a0a714c2942e05b8b51682b4560aa1522a05387c0f41e43c05e0ba1702d0590b015c2b04007e0f01b0350680c01782e0440840f01d03404c09011),(recBits% 11 0x695d2aa5345e8b515788f09e0bc05a8b496829852ca5144a8750c790f19e12d85acb516929c530a594a1702dc5a8b415c2b4550a91502985287c0f61782e85c0b21602b8550800fc1f03d06a0d0198310600bc1102104007c0f01d0380680c8130240440800f),(recBits% 11 0x1a594ae94d28a3145e8b514786f05e02d35a2b414c29752ca5144a8850ea19429e23c2780b596a2d25a0a694c1702d0570ac15629c530a50f81ec3c8780bc1742d8590b01582a83f07c0f01b0340660c41802f05c0b4110210400740e01b03204c09010)]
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
def z21 : ℕ × Shade := ((recBits% 11 0xe08a0d416614c19810861041254490920a11420819021813005449010a2124204988a1101883004b08a110148270340640a00e), 1)
def d21 : Data := ⟨![[(0, 7), (1, 0), (4, 4), (7, 8), (8, 2)], [(2, 7), (3, 6), (6, 8), (7, 2), (8, 5)], [(1, 3), (4, 0), (5, 2), (6, 4), (8, 8)], [(0, 2), (2, 5), (3, 7), (5, 6), (8, 0)]], ![[[3], [18]], [], [[18], [96], [18, 96]], [[12], [33], [24, 33]]]⟩
def k21 : Cache := ![(recBits% 11 0xd2ba554a694517a2b451e23c2780b5168ad0530a594aa94512a1d431e43c6788f09e02d85acb51692d0538a694c1702d85a8b415c2b4560aa1522a05387c0f61e43c05e0b41642c0560800fc1f03c06a0d01903105e0b8110210400780e81c03606809812),(recBits% 11 0xd2ba554a28bd16a2af11e0bc05a8b496829852ca5543a8650a790f19e13c05b0b596829c534a58b816e2d4568ac1562a8548a814e2985287b0f41e02f05d0b61682c8580ae1582a84007e0f81b0340640c41802d0440841001d03806c0d0130240440800f),(recBits% 11 0x1a574aa94d16a2b451e23c2780b5169ad25a0a614ba9652aa254428750ca14f21e12d85a8b496829c530a58b716a2d0570ad1562a4540a50f81ec3d0780ba1702c8580ae1001f83e0780d81a8330600bc1702d0440841001f03a0700d81a03204c08810),(recBits% 11 0x34ae94d28a2f45a8a3c3784f05e02d45a4b456829852ea594a289510a1cf21e23c2780b616b2d25a0a714d2965285c0b61682b8560aa14e2983e07b0f01782e85c0b61682c8580ae1581f83c06c0d4198310600b81102003c0740e01b02604808810)]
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
def z22 : ℕ × Shade := ((recBits% 11 0xe0ac13416824c384104a08c10606a8950aa048284508204304600a915124222842862090118228440640c0148280320580700c), 3)
def d22 : Data := ⟨![[(3, 8), (5, 6), (6, 4), (7, 0), (8, 5)], [(0, 6), (4, 5), (6, 1), (7, 4), (8, 2)], [(2, 8), (4, 0), (5, 1), (6, 7), (8, 4)], [(0, 8), (1, 7), (3, 6), (7, 5), (8, 0)]], ![[[96], [192], [9, 96]], [[129], [144]], [[36], [260], [18, 260]], [[3], [9], [3, 264]]]⟩
def k22 : Cache := ![(recBits% 11 0x34ae95529a2f45a8ad14788f056a2d25a2b414c29652aa5144a8750ca14f19e02d85acb494e2965285c0b61682b8568aa1522a0538a50f81ec3c85e0ba1702d85a0b21602b8560aa0fc1f03d06c0d41a0330620bc170220420800f81e03a0700d0190240440800f),(recBits% 11 0x1a574a694517a2d4568a3c4782f01692d0530a594aa94512a18f21e33c05acb496829c534a594a1702dc5b0b51682b8560ab1542a0538a60f81e83c05e0ba1682c8580ae1001f83e0780d81a8340660c81883005e0b81082003e0780e81b03404c09011),(recBits% 11 0xd2ba534a28b515788f09e0ad45a6b496829852ea594aa89510a19429e43c2780b616a2d25a0a714c2942e05b8ad1562a8548a814c2943d87a0f01782e85a0b215c2a84007e0f81e83606a0d0198320620c01782d0440841001f03806c0d0130240440800f),(recBits% 11 0x1a574a694517a2d451e23c2782b51692d15a0a614b295528a2543a863c8788f09e02d85acb496829a530a50b716c2d45a0ae15a2b0550a915029c5307c0f61e43c05e0ba1702d0590b015c2003d0780d81a8320600b8110210400780e81c03606809811)]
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
def z23 : ℕ × Shade := ((recBits% 11 0x704d05a0930e1142184104a08b034849010820640a600a9122240428849081242444808a112218420620c21242404608a1101882a04e0680c00c), 0)
def d23 : Data := ⟨![[(0, 4), (1, 8), (2, 3), (4, 1), (6, 2)], [(3, 3), (4, 2), (5, 4), (7, 7), (8, 5)], [(2, 8), (3, 1), (5, 2), (7, 3), (8, 4)], [(0, 2), (5, 3), (6, 6), (7, 4), (8, 1)]], ![[[3], [18], [3, 12]], [[144], [264], [10, 144]], [[12], [132]], [[96], [129], [96, 129]]]⟩
def k23 : Cache := ![(recBits% 11 0x34b295d2aa534a28c517a2b451e1bc2780b51692d15a0a614aa94512a2143a863c4784f016b2d45a4b414d2985285c0b716a2d0570ad1582a8548a814e2983e07a0f21e02f05a0b215c2b03f07a0f01b0350680c41802f0440840f01d03806809811),(recBits% 11 0x695529a2f45a8ad14788f09e0bc05a4b414c29652aa5144a8750ca14f21e33c2780b596a2d2538a614b2942e05a8b415c2b4558aa1502985287c0f61e82f05d0b81642b8550800fc1f03606a0cc1883005e0b81082003e0780e81c0360680c8130240440800f),(recBits% 11 0x34ae95528a2f45a8abc4784f056a2d25a2b414c296512a1d432853c878cf016c2d65a8b414e29a530a594a1702dc5a8ae15a2ac550a91502985287c0f61e83c05e0b816c2d0590b015c2b0550800fc1a8340640c41802f0440841001f03a0700d81a0260480880f),(recBits% 11 0x34ae95529a5145e8ad14788f05e02d45a4b456829652aa5144a863c6780b616b2d25a0a714d2965285c0b716c2d0570ad1542a4540a70f81ec3c8780bc1742e05a0b21602b8560800fc1f03d06c0d0198320620c01782e0440841001f03c0740e01b03404808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y8.B20


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y8.B24
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [84, 168, 304, 321, 386]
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

def z24 : ℕ × Shade := ((recBits% 11 0xe0ba0d412614c1841045802a148490108a1040c815021832a44288489212224045085108188308600900c81882905009c0a00d), 6)
def d24 : Data := ⟨![[(2, 5), (4, 3), (5, 1), (6, 7), (8, 4)], [(1, 5), (2, 8), (3, 4), (6, 2), (8, 7)], [(1, 7), (4, 2), (5, 5), (6, 3), (7, 0)], [(3, 5), (4, 8), (5, 0), (7, 4), (8, 3)]], ![[[36]], [[260], [10, 260], [34, 260]], [[144], [10, 144]], [[144], [33, 144]]]⟩
def k24 : Cache := ![(recBits% 11 0xd2ba534a28bd16a2af11e0bc05a8b4d6929852ea5944a8750ca14f21e13c05b0b51692d0538a614b2942e05a8ad1562a8548a814a1f03d0780bc1742d0590b015c2a84007e0f81e83606a0d0190310600bc1702d0440841001f03a0700d0130240440800f),(recBits% 11 0x1a574a694516a28f11e13c1780b5169ad25a2a614ba96528a2143a8650a790f11e02d85a4b414e29852c5b8b61682b8568ab1522a0538a614a1ec3c8780bc1742e05b0b21602b8560aa1001f83c06c0d4198310600b4110210400740e01b03204c08810),(recBits% 11 0x34b295d2aa534a28c517a2d451e13c1780b4d6829652aa514428750c790f09e02d45a4b414e29852c5c0b716a2b8568ab1522985287c0f61e82f05d0b81602b8550800fc1f03d0780d81a0330620c01782e05a0841001f03a0700d81a03204c09011),(recBits% 11 0x34ae95529a2f45a8ad14788f09e0bc05a8b494b295528a2543a8650a790f19e02d85acb494e29a530a594a1702dc5a8b415c2ac550a814c2943e07b0f41782e85c0b41642c0550800fc1f03d06a0d0198310600bc1102103e0780e81c0360680c8130240440800f)]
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
def z25 : ℕ × Shade := ((recBits% 11 0x70550798530660421841041512a148284d021812a25409010a210248440861081883004b0620980d0190300580a80d), 8)
def d25 : Data := ⟨![[(1, 6), (2, 5), (4, 1), (5, 3), (6, 7)], [(2, 0), (4, 4), (6, 6), (7, 3), (8, 5)], [(0, 3), (4, 6), (6, 4), (7, 7), (8, 0)], [(0, 7), (1, 3), (5, 0), (7, 5), (8, 6)]], ![[[6], [34], [66]], [[192], [24, 192]], [[17], [192], [5, 192]], [[33], [33, 264]]]⟩
def k25 : Cache := ![(recBits% 11 0x34b295529a514628bd14786f09e0bc05a8b4d68ad0530a5d4b294512a21432853c4784f016b2d25a0a694c1702d85a0ae1562a4538a50f81ec3c05e0ba16c2c8580ac1542003f07c0f01b0350680cc1883005e0b8168210400740e01b02604808810),(recBits% 11 0x34aa94d28a2f45a8abc4782b51692d0530a594aa8950ea19429e43c6784f016c2d65a4b414d2965285c0b716c2b8568ac1562a8540a714c2943d87a0f01782e85c0b41642c0570800fc1f03d06c0d41a0330620c01782d0440841001f03a0700d0130240440800f),(recBits% 11 0xd2ba554a68bd16a2b451e0bc05a8b496829852ca554a28950ea18f21e33c2780b616b2d25a0a714d2965285c0b716a2d0570ad1582ac550a915029c5307c0f61e83c05e0ba1702d0580ae1001f83e07a0f01a8340660c81883005c0881001f03c0740e01b02604808810),(recBits% 11 0x695d2aa5145e8b515a28f11e0bc05a8b4968ad0530a594aa94512a1d431e43c6784f016c2d65a8b496829c530a50b816e2d45a0ae15a2a8548a60f81e83c8780bc1742e05a0b21602b04007e0f81e83c06c0d4190310600bc170220420800e01b03404c09011)]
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
def z26 : ℕ × Shade := ((recBits% 11 0x705608a0b4126142284308209411604a855024248290108182302544851092102484808810e1802584608a0cc1502904c0900b00d), 4)
def d26 : Data := ⟨![[(4, 0), (5, 2), (6, 8), (7, 6), (8, 1)], [(0, 1), (1, 3), (3, 2), (6, 5), (8, 8)], [(0, 7), (2, 3), (4, 5), (7, 8), (8, 2)], [(2, 7), (4, 3), (6, 1), (7, 2), (8, 0)]], ![[[96], [24, 96]], [[3], [9], [9, 18]], [[144], [144, 260]], [[132], [144], [72, 144]]]⟩
def k26 : Cache := ![(recBits% 11 0xd2ba554a694516a2b451e23c1780b51692d152ca554a28950ea18f21e02d85acb494e29a52ca50b816e2d85a0ad1582a8548a814a1ec3d0790bc1742d8590ae1582003f07a0f01b0340660c81883005e0b8168220420800f81d03806c0d0190260480880f),(recBits% 11 0x1a574a694517a2d4568a3c4784f05e02d45a6b4968ad0530a5d4b295512a2143a863c8788f09e02d85a4b414e2985285c0b616a2d0570ad1582a0538a60f81ec3c85d0b81682c8580ae1581f83d0780d81a8320620b8110210400780e81c03606809812),(recBits% 11 0x695d2aa5345e8b514788f09e0bc05a8b454c296528a2543a863c878cf11e13c05b0b596a2d25a0a714d29852c5c0b71682b8568ac1562a8548a714c1f03d8790f01782d85a0b21602b04007c0f01b0350680cc190310600b8110210400780e81c03604808810),(recBits% 11 0x34ae95529a2f45a8abc4782f016a2d2530a5543a8650a790f19e13c05acb496829c534a58b816e2d85a8ae15a2ac550a915029c530a50f81ec3c05e0ba1702d0590b015c2a84007e0f81e83606a0d0198320620c01782e05a0841001f03a0700d81a0260440800f)]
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
def z27 : ℕ × Shade := ((recBits% 11 0x1c1341a82cc3845046083034829010820640a810c0152244484901092102484808a112214420620c2120230440660a8140250340640c00e), 5)
def d27 : Data := ⟨![[(0, 8), (2, 6), (4, 7), (6, 2), (8, 0)], [(1, 8), (4, 2), (5, 4), (6, 0), (8, 7)], [(1, 0), (3, 3), (5, 2), (7, 6), (8, 1)], [(0, 1), (2, 2), (4, 0), (5, 7), (7, 4)]], ![[[5], [5, 72]], [], [[34], [34, 260], [34, 264]], [[5], [129], [132]]]⟩
def k27 : Cache := ![(recBits% 11 0x695d2aa534a28bd16a28f11e13c15a8b4d68ad0530a5d4b294512a21431e43c4784f016c2d25a0a714c2965285c0b716c2d0570ad1582a8548a814e2983e07b0f01782e85b0b41642c0560800fc1f03606a0d0198320620bc170220420780e01b02604808810),(recBits% 11 0x1a574a694517a2d4568a3c4784f056a2d35a4b414c29752ca554a28850ea19429e43c2780b51692d0538a614b1702dc5a8b415c2b4558a91502985287c0f61e83c05e0ba1702c8580ae1542003f07c0f41b0350680cc1883005e0b41082003e0740d81a03204c09010),(recBits% 11 0x1a574aa94517a2d451e23c2782f016a2d25a0a594aa94512a1d432853c6784f016c2d65a8b414e29a5305c0b716a2d0570ab1522a05287c0f41e02e85c0b61642c0570ac1542003f07c0f01b0350680c41802d0440841001f03a0700d81a02604808810),(recBits% 11 0x34ae95529a514628bd16a28f0de13c1780b4d68ad052ea5943a863c8788f096c2d45a4b414e29a530a594a1702d85a0ae1582ac550a914e2983e07b0f21e02f05d0b61642c0560800fc1f03c06c0d41a0330640c41802f0440800f01d03804808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y8.B24


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y8.B28
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [84, 168, 304, 321, 386]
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

def z28 : ℕ × Shade := ((recBits% 11 0x3416824c298330211421820c0d50a4042484103205304548a892021442484093114224420620961182202a050098128240320600a80e), 6)
def d28 : Data := ⟨![[(0, 0), (1, 1), (4, 2), (6, 5), (8, 8)], [(4, 3), (5, 0), (6, 2), (7, 4), (8, 5)], [(0, 8), (5, 5), (6, 0), (7, 3), (8, 2)], [(1, 2), (3, 8), (4, 0), (5, 3), (7, 7)]], ![[[17], [18], [17, 260]], [[96], [17, 96]], [[192]], [[18]]]⟩
def k28 : Cache := ![(recBits% 11 0x34ae95529a5145e8b514784f05e02d45a6b414c29652aa5144a8850ea18f21e23c2780b616a2d0538a614a16e2d85a8b415c2b4560aa1522a05387c0f61e43c05d0b41642b04007e0f81e8360680c81883005e0b8110210400780e81c03404c09011),(recBits% 11 0x695d2aa534a28bd16a2b451e23c1780b51692d152ca554a28950ea19429e43c05b0b59692d0538a694b2942e05b8b61682b8568ac1542a4540a714a1f03d0790bc1742e05b0b015c2b04007e0f81e0350680cc190310600bc1702d0440841001f03a0700d0190260440800f),(recBits% 11 0x1a574aa94d28a2f45a8ad14788f056a2d25a2b414c296528a2543a863c878cf016c2d65a4b414e29a52ca50b816e2d8570ad1582a8548a814e1f03d87a0f21e02f05d0b816c2c8580ae1001f83d0780d81a8340640c41802f05c0881001f03c0700d81a02604808810),(recBits% 11 0xd2ca574aa94518a2f45a8ad14786f09e02d35a2b414ba9652aa514428750ca14f21e23c2780b616b2d45a0a694c2962e05b0b415c2b0558a914e2985287c0f61e02f05d0b21602b0550800fc1e03606a0d01802f05a0881001f03a0700d81a02604808810)]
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
def z29 : ℕ × Shade := ((recBits% 11 0x3822835049853066042382304180b0054490920a1242081902a0430054c91121212244448880c21101502804a0900d0190300580a80e), 5)
def d29 : Data := ⟨![[(4, 3), (5, 8), (6, 0), (7, 2), (8, 4)], [(0, 8), (1, 6), (3, 1), (7, 0), (8, 2)], [(0, 2), (2, 1), (6, 4), (7, 8), (8, 6)], [(1, 8), (4, 4), (5, 6), (6, 7), (8, 0)]], ![[[192], [192, 264]], [[264], [18, 264], [144, 264]], [[5], [5, 192]], [[18], [18, 72], [18, 96]]]⟩
def k29 : Cache := ![(recBits% 11 0x34ae95528a2f45a8abc4782b51692d1530a594aa94512a1d432853c878cf016c2d65a4b414e2965285c0b61682b8568ac1522a05287c0f41e42f05d0b61642c0570ac1001f83d0780d81a8340660c81883005e0b81102104007c0f01d03806c0d0190240440800f),(recBits% 11 0xd2ba5345e8b515a28f11e13c1780b51692d0530a594aa94512a1d431e43c6784f016c2d65a0a694c2942dc5b0b51682b8568ac1542a4538a60f61e43c05e0b81682c8580ac1001e83c06c0d4190310600b8110210400780e81c03604c09011),(recBits% 11 0xd2aa534a28bd16a28f11e0bc05a4b456829852ca5144a8750c790f19e02d65a4b414e29a52c5c0b716c2b8568ac1562a8548a814e2983e07b0f41e42f05d0b816c2d0590b015c2003f07c0f01b0350680cc190310600bc170220420800f01c03604c09010),(recBits% 11 0x34ae95529a2f45a8ad14788f09e0bc05a8b4d6829852ea594aa94512a1d432853c8784f016c2d25a0a714c2962e05b8b51682b8568ab1502985287c0f61e83c05d0b81642c0570aa0fc1f03d0780d81a8340660c41802f05c0b41102003e0740e01a03204c09011)]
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
def z30 : ℕ × Shade := ((recBits% 11 0x70550598530611c12823041802a2542a812124040a810c11532424808510812224045849090118228440600a41301a0320580a00c), 3)
def d30 : Data := ⟨![[(2, 2), (3, 5), (4, 4), (5, 1), (7, 6)], [(0, 6), (1, 7), (5, 2), (6, 0), (7, 8)], [(0, 8), (2, 4), (4, 2), (6, 7), (8, 1)], [(3, 6), (4, 1), (5, 5), (7, 2), (8, 0)]], ![[[12], [144], [12, 144]], [[33], [34]], [[17], [260], [12, 17]], [[24], [144], [144, 264]]]⟩
def k30 : Cache := ![(recBits% 11 0x34b295d2aa514628bd16a2af09e0bc05a6b414ba9652aa2143a8650a790f09e02d85acb516829c534a614a1702d85a8ae1582ac550a914e2985287c0f61e02f05d0b61682c8580ac1542003e06c0d41a0310600b41082003e0740e01b0260440800f),(recBits% 11 0x1a574aa94d28a3145e8b514784f05e02d35a4b456829652aa514428750c790f09e02d85a8b496829c530a50b816e2d45a0ad1542a45307c0f41e43c05e0ba1702d0590b015c2003f07c0f41e03606a0c81883005e0b8110210400740e01b03404c09011),(recBits% 11 0xd2ba554a68b514784f05e02d45a6b456829852ea594a289510a1d431e43c4780b616a2d25a0a714c2965285c0b716c2d0570ad1582ac548a814e2983e07b0f21e02f05d0b61682c85607e0f81e03606a0cc190310600bc110210400780e81c03604808810),(recBits% 11 0x695d2aa5345e8b515a28f11e13c05a8b414b295528a2543a8650a790f19e13c05b0b596a2d2538a694b2942e05b8b51682b8568ab1542a0530a50f61e82f05d0b81682c8580ae1542003f07c0d81a0330620c01782e0440841001f03a0700d0190260480880f)]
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
def z31 : ℕ × Shade := ((recBits% 11 0xd06a0b30a11420822c09802a3482849021812a254085092122240450880c41843004808c110180290500940d01902e0380680c), 1)
def d31 : Data := ⟨![[(0, 3), (1, 2), (4, 6), (6, 8), (8, 7)], [(2, 0), (3, 6), (6, 7), (7, 3), (8, 8)], [(0, 4), (2, 5), (4, 8), (5, 3), (7, 6)], [(1, 8), (3, 4), (5, 6), (7, 7), (8, 3)]], ![[[3]], [[72]], [[5], [17], [132]], [[10], [10, 36]]]⟩
def k31 : Cache := ![(recBits% 11 0xd2ba554a694517a2d451e23c2782f016a2d35a0a614ba9652aa5144a8850ea18f21e23c05b0b51692d0538a614a16e2d85a8b415c2b4560aa1522a0538a60f61e43c05e0ba1682c8580ac1001f83e07a0f01b0350680c41802f0440840f01d03606809011),(recBits% 11 0x34ae95528a2f45a8abc4782f016a2d25a2b414c29652aa2543a8650a790f19e13c05b0b594e29a52ca50b816e2d4570ad1582ac550a915029c5307c0f61e02f05d0b816c2d0590b015c2b0550800fc1f0360680c81883005e0b4110210400700d81a0260480800f),(recBits% 11 0x1a594ae95528a3145e8b514786f09e02d35a2b414ba96510a1d431e43c4784f016c2d65a8b496829c534a614b1702d85a0ae1582a8548a714c1f03d8790f01782e85b0b41642c04007e0f81e0360680cc190310600bc170210400780e81c02604808810),(recBits% 11 0x34ae95528a2f45a8ad14788f09e0bc05a8b4968ad0530a594a28950ea19429e43c6784f016c2d65a8b414e29a5305c0b51682b8568ab1522a0530a50f81e83c05e0ba1702d8590b015c2b0550800fc1f03c06a0d01883005e0b41102103e0740e01b03404c08810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y8.B28
