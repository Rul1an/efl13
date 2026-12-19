module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y2.B8
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [14, 176, 196, 296, 336]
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

def z8 : ℕ × Shade := ((recBits% 11 0x701601c0150250ca082702a0340562288905208408608911202162484888810e18830852092118228440740e41c02502c0500680c), 4)
def d8 : Data := ⟨![[(2, 1), (5, 7), (6, 3), (7, 6), (8, 5)], [(1, 0), (4, 5), (6, 6), (7, 3), (8, 2)], [(1, 6), (2, 3), (3, 0), (5, 2), (7, 8)], [(2, 0), (3, 1), (4, 8), (5, 5), (6, 7)]], ![[[36], [384], [36, 72]], [[18], [130], [130, 257]], [[36]], [[72], [72, 260]]]⟩
def k8 : Cache := ![(recBits% 11 0x7c1780a2f45a8ad0da1942e85507a0d415562aa552aa14628b514a2543a863c878cf016b2d25a0a714d296528a494828c5145c0b615c2b4560a915029c5287c0f41e43c0680ce1983285e0ba1702d85a0b21602b8550620c01782e05a0700d81a0260480800f),(recBits% 11 0xf82f03e028bd16a2b45286d0ca1742283505558aa954aa851ca3144a8750ca14f21e33c2780b616b2d0538a694b292520a30b816e2d45a0ae15a2b0558a915029c530a50f81ec3c0680ce1983205d0b81642c0570aa0c01782e05a0740e01b03204c08810),(recBits% 11 0xf83f05e07c0517a2d4528750da1942e84d08a0f41955aa9550a354628b510a1d432853c8788f09e02d85acb496829a530a5949290518a28b816c2b8560ab14e2985287c0f61e4340670cc1902f05c0b61642c0570ac1541882e05a0740e01b03204c09011),(recBits% 11 0x7c1f82f03e028c517a2b43a86d0ca1742a84d08a0f41a82aac556aa95428e518a2d45289510a1d429e23c2780b516829a52ca514828e5185c0b616a2b8560aa1522985287c0f61e0340670ca1782e85b0b41602b0550620c01782d03a06c0d0130240440800f)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x1c0580700542a8104605404620b0510a20414825031823026009112121241482092110218428620a41442804909011c1d82604a0900700c), 4)
def d9 : Data := ⟨![[(1, 7), (2, 5), (3, 1), (7, 0), (8, 6)], [(2, 3), (3, 2), (4, 1), (5, 8), (7, 5)], [(2, 6), (3, 5), (4, 0), (5, 3), (7, 8)], [(1, 0), (4, 6), (5, 5), (6, 8), (8, 3)]], ![[[130], [384]], [[136], [17, 136], [34, 136]], [[136], [5, 136], [20, 136]], [[18], [18, 96]]]⟩
def k9 : Cache := ![(recBits% 11 0x1f05e068bd16a294368650ba1141a82aac552aa14628b512a1d432853c878cf11e12d65a4b414e29a530a594929051ca31451702dc5b0b415c2b4558a814e2985287c0f61e43c0680ce1982f05d0b816c2c8580ae1582a8310600b80e81b03204c09011),(recBits% 11 0x1f07e0bc0f80a3145e8b50ea1b43285d0aa1342283505556aa946a8c516a294428750ca14f21e23c2780b616b2d45a0a714d298528a494828e5185c0b616a2b8558aa15229c530a50f81ec3c0680ce1942f05d0b61642b0550620c01782d03a0700d81a0240440800f),(recBits% 11 0x1f07e0bc0f80a3145e8b515a1d4368650ba1542684507a0d415552a851aa3145a8850ea19429e43c4784f016c2d65a8a714d29852ca514928e518a28b816c2d4570ac1562a8548a714c1f03d8780d019c3285e0b61682c0560aa0c41802f05a0740e01a0260480880f),(recBits% 11 0x7c1f82f03e028bd16a2b45286d0ca1742283d06a0aaad552a9550a3946a8c512a2143a8650a790f09e02d85a8b414e29852ca394628a2e05b8b51682b8568ab1522a05287c0f61e83c0680ce1983205d0b81642b8550620c01782e05a0740e01b03404c09010)]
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
def z10 : ℕ × Shade := ((recBits% 11 0x3502514a19410460840a813015893115848891020b408608c01222144248408911021c310610a61282404608a1101c8250480580a00e), 4)
def d10 : Data := ⟨![[(3, 0), (4, 3), (5, 1), (6, 2), (8, 8)], [(3, 1), (4, 0), (5, 2), (6, 8), (7, 3)], [(2, 1), (4, 2), (6, 3), (7, 7), (8, 5)], [(1, 1), (2, 7), (3, 8), (5, 6), (7, 2)]], ![[], [], [[260], [17, 260]], [[130], [36, 130]]]⟩
def k10 : Cache := ![(recBits% 11 0x7c1f82f0345e8b514a1b43285d0aa0f41a82aac556aa954a8d518a2d45289510a19429e43c2780b616a2d2538a614b294524a39461702dc5a8ae15a2a8540a614a1f03d87a0ce1983205e0ba1702d0590b015c2a8310600bc0e81c0360680c8130240440800f),(recBits% 11 0x7c1f82f0145e8b515a2943a86d0ca1742a84d08a0d41555aaa552a3145a8a510a1d431e43c2780b616a2d2538a614b294524a39451702dc5a0ad1562a8548a614a1f03d87a0d01983205e0ba1702d0590b015c2a83005e0b80e81c0360680c8130240440800f),(recBits% 11 0x7c1781f0145e8ad0da1942e85508a0f415552a9550a394628b514a2543a863c6784f016c2d65a4b414e296528a494828c5145c0b716c2d4570ad1562a8548a814e2985287c0f61e83c0680ce1982e85c0b41642b8550620c01702d03806c0d0130240440800f),(recBits% 11 0x7c1f82f03e028c517a2d4528750ca1742283d06a0aaad54aa851aa2d4428750c790f11e13c05b0b59692d0538a694c292520a394628a2e05b0b415c2b0558a914c2943e0790f01a0338640bc1742e05b0b21602b8550620c01702d03a0700d81902604808810)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x380b00e00a8528a5041180b01189311582b011120b3004288490820c410450850c4184298490880e01381602a0500700d), 0)
def d11 : Data := ⟨![[(1, 5), (2, 4), (3, 7), (5, 8), (6, 3)], [(1, 3), (2, 5), (4, 7), (5, 6), (7, 2)], [(2, 3), (3, 2), (6, 8), (7, 5), (8, 1)], [(3, 3), (4, 5), (5, 7), (6, 2), (8, 8)]], ![[[34], [66], [20, 66]], [[18]], [[260], [65, 260], [130, 260]], []]⟩
def k11 : Cache := ![(recBits% 11 0xf84f07e07c0518a2f45a8a50ea1b43285d08a0f41a82aac556aa14728c516a254428750ca14f11e13c05acb496829a52ca414728c2e05b0b415c2b0548a714c2943e07b0f21e0340660c81782e85c0b61642c0570ac1541882e05a0740e01902604808810),(recBits% 11 0xf83f03e028bd16a2943a86d0ca1742684507a0caad552a9550a354628b510a1d432853c8788f09e02d85acb51692d0538a694b292520a39451702d85a0ae1582ac538a614a1f03c8780d019c3205d0b61642c0560aa0c41802f05c0b40e81c03204c08810),(recBits% 11 0x3e0bc0f80a2f45a86d0ca1742a84507a0cab1552a851ca2d4528950ea19429e33c2780b616b2d0538a694b294524a31451702dc5b0b515c2b4560ab1542a4540a714a1f03d87a0f01a0338650bc1742e05a0b015c2b0550620c01681d03806c0d0130240440800f),(recBits% 11 0x7c1f81f0145a8ad14a1b43285d0aa1141e832ac556aa954a8d518a2d45289510a1d432853c8784f016c2d45a4a714b294524a39451702dc5a8b415c2b4558aa1522985287c0f61e8338660c81782e05a0b21602b8550600bc1701d0380680c8130240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y2.B8
