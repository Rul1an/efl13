module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y13.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [162, 196, 296, 336, 385]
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

def z0 : ℕ × Shade := ((recBits% 11 0x381b0254094504e04c08622c4145a42482608c0122242424838c11242444808610a1843004a092120230320600a0130250480680c815), 6)
def d0 : Data := ⟨![[(1, 4), (2, 1), (3, 2), (7, 7), (8, 0)], [(0, 1), (3, 8), (4, 5), (6, 7), (7, 4)], [(4, 8), (5, 0), (6, 4), (7, 1), (8, 7)], [(0, 3), (2, 4), (5, 1), (6, 0), (8, 2)]], ![[[10], [136]], [[9], [17], [65]], [], [[5], [5, 96]]]⟩
def k0 : Cache := ![(recBits% 11 0x1a2f45a8a50da1942d6a2d25a2b4154aa83c878cf11e13c05b0b59692d0538a694b292520a394628a3d0798f11e02e05b0b41522a0538a614a1f03d8790f019c330640bc1702d8590b015c2b04007e0f01b0350620b8168220420800e81c03204808810),(recBits% 11 0x1a3145e8b514a1d4368650ba14b4d68ad0556aa9541e43c2780b616a2d0538a614b294524a38f41e63c4780b816c2d45a0a915029c5307c0f61e0340670ca1902f05b0b41602b04007e0f01b0350680c4178220420800f81e03a0700d81a02604808810),(recBits% 11 0xd17a2d45686d0ca174296a2d25a2ab1552a83c878cf016c2d65a4b414e29a52ca51492905187a0f31e42dc5b0b41522a0538a50f81ec3d0790d019c3305d0b816c2c8580ac1001f83e07a0f01b0340660c81802f05c0b41102104007c0f01d03806c0d0190260480880f),(recBits% 11 0xd17a2d45286d0ca16b5169ad25a2b41562aa552aa0f21e13c05b0b51692d0530a594a29251ca30f31e23c05c0b71682a4540a60f81ec3d0790d01983205e0ba1702d85a0b21602b84007e0f81e03606a0cc190310600bc170220420800f01c03604c08810)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x70254394504a08b1251290520222442880c11802404288490818024c430850a41402504908c0c4158250480640c01602a0500700c), 1)
def d1 : Data := ⟨![[(4, 7), (5, 3), (6, 6), (7, 5), (8, 2)], [(0, 8), (4, 2), (5, 7), (7, 0), (8, 5)], [(1, 4), (3, 5), (5, 0), (6, 3), (7, 6)], [(2, 0), (3, 6), (6, 2), (7, 8), (8, 3)]], ![[[96], [144], [144, 260]], [], [[96], [18, 96]], [[12], [260], [12, 144]]]⟩
def k1 : Cache := ![(recBits% 11 0x68bd15a294368650ba14b51692ac554aa4f21e02d85acb496829c534a5949290518a28f41e63c85c0b716c2d0548a814a1f03d87a0f21a0330650bc1742d8590b015c2b03f07c0f41e03606a0d0198320620c01782d0440841001e03a0700d81a0260440800f),(recBits% 11 0xd17a2d4568a50ca174296a2d25a0ab154aa83c6784f016c2d65a8b496829c534a594a29251ca30f41e63c05c0b716a2a4540a60f81e83c0670cc1902f05d0b81682c8580ae1001f83e0780d81a8340660c41802f05c0881082003e0780e81c03404808810),(recBits% 11 0x68bd16a2b4528750da16b4968ad0556aa9541e43c05b0b516829c530a594928c5147a0f31e23c05c0b716a2d0540a614a1f03d8780d019c330640ba1702d8590b015c2b04007e0f81e03606a0d01882f05a0881001f03a0700d81a03204c09011),(recBits% 11 0xd17a2d4368650b5a4b45682ac554aa0f21e33c2780b616b2d0538a694b294524a41461e83cc790f11e02e05b0b51522a0538a50f81ec3d0680ce1983285e0ba1702d0590b015c2b0550800fc1b0340640c01782d0420800f81d03806c0d0130240440800f)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x703605c0950aa0ca294102d88b1051290911221246428849082083046009210c214310610c0140250480620a01301a03205c0680c), 3)
def d2 : Data := ⟨![[(3, 0), (4, 8), (5, 1), (6, 5), (8, 2)], [(0, 2), (2, 7), (5, 8), (7, 0), (8, 1)], [(1, 4), (2, 5), (4, 2), (5, 7), (7, 8)], [(0, 5), (1, 0), (6, 2), (7, 1), (8, 4)]], ![[[72], [96], [96, 258]], [[5], [260], [33, 260]], [[18], [36], [144]], [[65], [65, 258], [65, 260]]]⟩
def k2 : Cache := ![(recBits% 11 0x1a2f45a8ad0da194296a2d35a4b41562ab554aa4f21e12d85a8a714c296528a494628a3d0798f01702dc5a8b41522a0530a50f81ec3d0680ce1902f05c0b41642c05707e0f81e83606a0cc1883005e0b81102104007c0f01d03806c0c8130240440800f),(recBits% 11 0xd16a2943685d0a5a8b4968ad0558aa954aa83c8784f016c2d65a4b414e29a530a514828e5187a0f31e23c05c0b71682a4540a60f81ec3d0780ce1983205e0ba1702d85a0b215c2b04007e0f81a8340660c81883005e0b8110210400780e81c02604808810),(recBits% 11 0x34628bd16a294368650b5a6b4555aaa552aa0f21e23c2780b596a2d25a0a714c296524a414728c5147a0f11e02e05b0a914e2985287c0f21e0340670c81782e8590b01582a84007e0f01b0350680cc1883005e0b8110210400700d81902604808810),(recBits% 11 0x68bd16a294368650a5a4b45682ac554aa5541e43c6780b616b2d25a0a714d294524a30f41e63c8788f016e2d85a8b41522a0538a60f81ec3d0790f01a0330650c81782e85c0b21602b84007e0f41e0360680c81802f05c0881082003c0740e01b03404c09011)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x1c0d8170254394304a08c0a810a2120a22442608c09222404288490820a410608c012421c310610c0140250310600ac1301902c0500700d), 6)
def d3 : Data := ⟨![[(0, 2), (4, 5), (5, 7), (6, 1), (8, 3)], [(1, 3), (2, 7), (3, 1), (7, 8), (8, 0)], [(0, 1), (3, 0), (5, 5), (6, 2), (7, 3)], [(1, 0), (2, 8), (6, 4), (7, 5), (8, 1)]], ![[[48], [65], [24, 65]], [[10], [12]], [[65], [72]], [[258], [36, 258]]]⟩
def k3 : Cache := ![(recBits% 11 0x1a2f45a8ad14a1b432852d45a6b49562ab554aa5541e43c2780b616a2d0538a594a28e518798f01702dc5a8b41522a05307c0f61e0340660c81782e85c0b41642c05707e0f81e83c06c0d41a0330640c41802f05c0881082003e0740e01b02604808810),(recBits% 11 0x68bd16a294368650b5a8b4968ad0558aa5541e43c6788f09e02d85acb496829c534a614929051ca30f41e63c8788b816e2d85a0a914e2985287c0f61e0340670c81782e85c0b61602b8560aa1001f8360660c41802e05a0881082003a0700d81902604808810),(recBits% 11 0xd18a2f45a8ad14a1d43685d0a5a4b45682ab554aa0f21e13c05b0b414e29852ca514728c3cc788f01702dc5a8b41522a05307c0f61e83c0680ce1983285e0ba1702d85a0b21602b83f07c0f01b0350680c81883005e0881001f03c0740e01a02604808810),(recBits% 11 0x345e8b514a1942d6a2d25a2b41562aa552aa0f21e33c2780b61692d0538a694b292520a31451e83cc790f11e02e05b8b41522a0538a50f81ec3d0790f019c330640bc1742d8590b015c2b04007e0f81e03606a0d01883005c0b4110210400740d81902604808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y13.B0
