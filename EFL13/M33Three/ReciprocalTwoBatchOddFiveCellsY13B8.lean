module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y13.B8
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

def z8 : ℕ × Shade := ((recBits% 11 0x381b02d4194104a08409810c4d44a42482901111813004889010a21230849091120218420620c2144280440560941201802c0380680c), 3)
def d8 : Data := ⟨![[(0, 8), (4, 5), (6, 4), (7, 1), (8, 0)], [(0, 2), (1, 4), (6, 7), (7, 0), (8, 8)], [(1, 5), (2, 2), (3, 7), (5, 6), (8, 4)], [(2, 6), (3, 2), (6, 1), (7, 5), (8, 7)]], ![[[17], [65], [65, 144]], [[3], [65], [10, 65]], [[36], [260], [24, 260]], [[72], [260], [36, 72]]]⟩
def k8 : Cache := ![(recBits% 11 0xd17a2d45286d0ca174296a2d25a0ab154aa83c878cf09e02d85acb414e29a52ca514828c3d0798f01702dc5b0b51682a4540a70f81ec3d0780d019c330640ba1702d0590ae0fc1f03d0780d81a8340660c41802f05c0881001f03c0740e01a02604808810),(recBits% 11 0x345e8b515a294368650a5a8b45682ac554aa0f21e33c2780b616b2d25a0a714d294524a30f41e63c8780b816e2d45a0a915029c5307c0f61e83c8780d019c330650c81782e05a0b21602b8560800f81e83c06a0d0190310600bc170220420800f01d03806c09812),(recBits% 11 0x68bd16a1b43285ad45a6b45682ab552aa0f21e23c2780b616b2d2538a614b292520a394628a3c8788f01702d0548a714c1f03c8780d019c330640bc1742e05b0b21602b8560aa1001f83c06c0d4198310600b8168220420800e01b03204c09010),(recBits% 11 0x345a8ad0da1942e852d25a2b41562aa550790f19e13c05b0b414e29a52ca494828c5147a0f31e43c4780b716c2d4548a714c2943e07b0f41a0338660ca1782e85c0b61682c8580ac1542003f07c0d81a8340640c41802f05a0881081f03a0700d81a0240440800f)]
theorem table8 : correct roots z8.1 d8 k8 = true := by decide +kernel
theorem single8 : fast roots z8.1 z8.2 d8 k8 1 = true := by decide +kernel
def q8 := quick z8.1 z8.2 d8 k8 2
theorem step8_0 : (pairRows.take 40).all q8 = true := by decide +kernel
theorem step8_1 : ((pairRows.drop 40).take 40).all q8 = true := by decide +kernel
theorem step8_2 : ((pairRows.drop 40).drop 40).all q8 = true := by decide +kernel
theorem double8 : fast roots z8.1 z8.2 d8 k8 2 = true := by
  change pairRows.all q8 = true
  apply joinRows 40 step8_0
  apply joinRows 40 step8_1
  exact step8_2

theorem tray8 : OddFour.Cells.check roots z8.1 z8.2 d8 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table8 single8 double8
theorem pass8 : certifyFull roots z8.1 z8.2 d8 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray8,by decide +kernel⟩
theorem ready8 : readyFull (base roots) (OddTwo.Small.colour z8.1) z8.2 := wordFull lab tri pass8
def z9 : ℕ × Shade := ((recBits% 11 0x703604a8728608c108150260428a480889109823004808490620a308608c0120214420610c01482884a0900c81883004c06c0a80c), 1)
def d9 : Data := ⟨![[(0, 7), (4, 2), (5, 6), (6, 3), (7, 8)], [(1, 3), (3, 5), (5, 0), (6, 4), (7, 7)], [(1, 6), (2, 4), (5, 8), (6, 7), (7, 3)], [(0, 8), (2, 5), (4, 4), (7, 2), (8, 0)]], ![[[33], [48], [65]], [[10], [96], [96, 258]], [[6]], [[5], [17]]]⟩
def k9 : Cache := ![(recBits% 11 0x34628b515a2943a86d0ca16b4d692d0556aa5541e43c2780b616a2d25a0a714c294524a30f41e62e05b8b51682a45307c0f41e0340670c81782e85c0b41642c0570800fc1f03d06c0d41a0330640c41802f05c0841001f03c0740e01b02604808810),(recBits% 11 0x1a3145e8b515a1b43285ad35a4b45682ab554aa0f21e02d85a8b414e29852ca494728c514798f11e02e05b8b51682a4540a60f81ec3d0680ce198328640bc1742e0590b01582a83f07c0f01b0350620bc168220420800f81d03806c0d01902604808810),(recBits% 11 0x1a2f45a8a50ea1942d69ad25a2b4155aaa552790f09e02d85a8b496829c530a594928e5187a0f11e02e05b8b41502985287b0f41e43c0680ce1982f05d0b816c2c8580ae1582a84007c0f01b0350680cc1883005e0b41102103a0700d81902604808810),(recBits% 11 0x345e8b514a1b43285d0a5a8b45682ac554aa5541e43c6788f016c2d65a8b496829c530a594a292520a39461e83cc788f01702dc5b0b41522a0538a60f81ec3c8780d019c3205e0ba1682c0560800fc1f03c06a0d0198320620c0170220420800e81b02604808810)]
theorem table9 : correct roots z9.1 d9 k9 = true := by decide +kernel
theorem single9 : fast roots z9.1 z9.2 d9 k9 1 = true := by decide +kernel
def q9 := quick z9.1 z9.2 d9 k9 2
theorem step9_0 : (pairRows.take 40).all q9 = true := by decide +kernel
theorem step9_1 : ((pairRows.drop 40).take 40).all q9 = true := by decide +kernel
theorem step9_2 : ((pairRows.drop 40).drop 40).all q9 = true := by decide +kernel
theorem double9 : fast roots z9.1 z9.2 d9 k9 2 = true := by
  change pairRows.all q9 = true
  apply joinRows 40 step9_0
  apply joinRows 40 step9_1
  exact step9_2

theorem tray9 : OddFour.Cells.check roots z9.1 z9.2 d9 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table9 single9 double9
theorem pass9 : certifyFull roots z9.1 z9.2 d9 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray9,by decide +kernel⟩
theorem ready9 : readyFull (base roots) (OddTwo.Small.colour z9.1) z9.2 := wordFull lab tri pass9
def z10 : ℕ × Shade := ((recBits% 11 0x1c0b506a041282302a04c08624c458828b480888c1181242420831041843004888510818830853094118228440620c0150280480580700d), 2)
def d10 : Data := ⟨![[(1, 3), (5, 7), (6, 4), (7, 0), (8, 8)], [(3, 8), (4, 0), (5, 1), (7, 3), (8, 4)], [(0, 0), (2, 5), (3, 7), (6, 8), (7, 6)], [(0, 8), (5, 4), (6, 0), (7, 5), (8, 1)]], ![[[258], [136, 258]], [[136], [144], [48, 136]], [[65], [24, 65], [65, 136]], [[65]]]⟩
def k10 : Cache := ![(recBits% 11 0x68bd16a2b45286d0c5a8b4968ad0558aa5541e43c6780b616b2d25a0a714d296524a414628a3d0798f21e02e05b8b61682a4540a70f81ec3d0790f019c330650c81782e85b0b21602b8550800fc1f03d06c0d41a0330620c01782e05a0881001f03a0700d01902604808810),(recBits% 11 0x345e8b515a294368650ba14b51682aa552790f19e13c05b0b596a2d2538a694b294524a414728c5147a0f31e02e05b8b51682a4530a50f81ec3d0680ce1982e85c0b41642c0570aa1001f03d06c0d41a0330620c0170220420800f01c0360680c8130240440800f),(recBits% 11 0x68bd16a2943a86d0ba14b4d692d15a0aad54aa83c4784f016c2d25a0a714c296528a49471e83cc790f01702dc5b0b41522a0538a60f61e43c0680cc1902f05d0b816c2d0590b01582003f0780d81a8320620c0170220420800e81c03604808810),(recBits% 11 0x1a2f45a8ad14a1b43285d0a5a4b45682ac554aa0f21e33c05b0b59692d0534a594a2925187a0f21e02e05b8b61682a4540a70f81ec3d0790f01a0338660ca1782e85c0b41642c0570ac1001f83e07a0f01b0340660c81802f05c0881081f03c0740e01b02604808810)]
theorem table10 : correct roots z10.1 d10 k10 = true := by decide +kernel
theorem single10 : fast roots z10.1 z10.2 d10 k10 1 = true := by decide +kernel
def q10 := quick z10.1 z10.2 d10 k10 2
theorem step10_0 : (pairRows.take 40).all q10 = true := by decide +kernel
theorem step10_1 : ((pairRows.drop 40).take 40).all q10 = true := by decide +kernel
theorem step10_2 : ((pairRows.drop 40).drop 40).all q10 = true := by decide +kernel
theorem double10 : fast roots z10.1 z10.2 d10 k10 2 = true := by
  change pairRows.all q10 = true
  apply joinRows 40 step10_0
  apply joinRows 40 step10_1
  exact step10_2

theorem tray10 : OddFour.Cells.check roots z10.1 z10.2 d10 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table10 single10 double10
theorem pass10 : certifyFull roots z10.1 z10.2 d10 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray10,by decide +kernel⟩
theorem ready10 : readyFull (base roots) (OddTwo.Small.colour z10.1) z10.2 := wordFull lab tri pass10
def z11 : ℕ × Shade := ((recBits% 11 0x703604a8104a08c1081302189a8a512905111813004889010a20c4146109010c214420620c21802905008e0c41802b04a0640b00c), 6)
def d11 : Data := ⟨![[(1, 7), (3, 1), (6, 0), (7, 3), (8, 2)], [(2, 0), (4, 3), (5, 8), (6, 7), (7, 1)], [(0, 0), (1, 5), (5, 2), (7, 7), (8, 4)], [(0, 3), (5, 5), (6, 2), (7, 0), (8, 8)]], ![[[258], [72, 258]], [[36], [96], [24, 36]], [[33], [33, 66], [33, 258]], [[96]]]⟩
def k11 : Cache := ![(recBits% 11 0xd17a2d4568650b5a4b45682ac554aa0f21e13c05b0b596829c534a5949290518a28f41e63c8788f01702dc5b0b41522a0538a60f81ec3d0680ce198328640bc1742d8590b015c2b0550800f81e03606a0d01802f05a0841001f03a0700d81a03204c09011),(recBits% 11 0x1a3145a8ad0ea1b432852d35a4b4155aaa552aa0f21e02d85a8b496829c530a594a29251ca31451e83cc780b716a2a4530a50f81e83c0680ce1982f05d0b81642c0550800fc1f03606a0cc190310600bc1702d0440841001f03a0700d81a0240440800f),(recBits% 11 0x1a2d4568a50da194296a2d15a0aa954aa83c878cf09e02d85acb516829a530a514929051ca30f31e23c05c0b716a2d0548a60f81e83c8780d019c330640bc1742e0590b015c2b04007e0f81e83c06c0d41a0320620c0170220420780e01b03404c09011),(recBits% 11 0x1a2f45a8ad14a1b43285ad45a2b41562aa552aa0f21e32d85acb414e29a52ca51492905187a0f31e43c05c0b716c2d0548a814e1f03d87a0f21e0340670cc1902f05c0b61682c0570ac1001f83e07a0d41a0330640c41802e0440840f81e03a0700d81a02604808810)]
theorem table11 : correct roots z11.1 d11 k11 = true := by decide +kernel
theorem single11 : fast roots z11.1 z11.2 d11 k11 1 = true := by decide +kernel
def q11 := quick z11.1 z11.2 d11 k11 2
theorem step11_0 : (pairRows.take 40).all q11 = true := by decide +kernel
theorem step11_1 : ((pairRows.drop 40).take 40).all q11 = true := by decide +kernel
theorem step11_2 : ((pairRows.drop 40).drop 40).all q11 = true := by decide +kernel
theorem double11 : fast roots z11.1 z11.2 d11 k11 2 = true := by
  change pairRows.all q11 = true
  apply joinRows 40 step11_0
  apply joinRows 40 step11_1
  exact step11_2

theorem tray11 : OddFour.Cells.check roots z11.1 z11.2 d11 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table11 single11 double11
theorem pass11 : certifyFull roots z11.1 z11.2 d11 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray11,by decide +kernel⟩
theorem ready11 : readyFull (base roots) (OddTwo.Small.colour z11.1) z11.2 := wordFull lab tri pass11
def batch : Palette := [z8, z9, z10, z11]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready8
  · exact ready9
  · exact ready10
  · exact ready11
end EFL13M33Three.QuadNine.OddFive.Cells.Y13.B8
