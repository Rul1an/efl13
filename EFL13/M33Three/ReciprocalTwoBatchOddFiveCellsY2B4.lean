module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y2.B4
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

def z4 : ℕ × Shade := ((recBits% 11 0xe01a8728a04c0880d01588b10584b010520640a810c11813004889090920824c440851081802904a0920e81c83804a0580a00f), 0)
def d4 : Data := ⟨![[(2, 2), (3, 5), (4, 3), (7, 6), (8, 1)], [(2, 6), (5, 2), (6, 4), (7, 1), (8, 5)], [(0, 4), (1, 5), (2, 1), (3, 8), (8, 7)], [(3, 3), (4, 2), (5, 6), (6, 5), (7, 8)]], ![[[24], [384], [24, 384]], [[384], [20, 384], [72, 384]], [[3], [5]], [[72], [72, 384]]]⟩
def k4 : Cache := ![(recBits% 11 0xf82f0345e8b515a1b42e85507a0d415562aa550a394628b514a2543a8650a790f19e23c2780b616a2d0538a694c296520a394628a2e05b8b616a2b4560ab1542a4540a614a1ec3c0680ce1942f05b0b41642c0560aa0c41802f03a0700d8130240440800f),(recBits% 11 0xf82f0145e8b515a1b43285d0aa1141e832ac554aa55428e516a2944a8750ca14f21e33c05b0b596929c534a514928c5145c0b716c2b8560aa1522a0538a50f81e83c8780d019c3285e0ba1702d8590b015c2b0550620c01782d03806c0d0130240440800f),(recBits% 11 0xf83f05e07c0517a2b45286d0ca1542283d06558aa954aa851ca354628850ea18f19e23c2780b616a2d25a0a714d298528a494828c2e05a8b415c2b4550a915029c5307c0f21e0340670ca1782e85c0b41642c0570ac0c41782e03a07009811),(recBits% 11 0x7c1f82f014628bd16a2b4528750da1942e84d08a0d41555aaa552a354628b514a2143a8650a790f09e02d85a4a714c294524a394628a2dc5a8b415c2b4558aa1522a05307c0f61e8340670cc1902f05d0b41642c0570aa0c41802f03a06c0d0190240440800f)]
theorem table4 : correct roots z4.1 d4 k4 = true := by decide +kernel
theorem single4 : fast roots z4.1 z4.2 d4 k4 1 = true := by decide +kernel
def q4 := quick z4.1 z4.2 d4 k4 2
theorem step4_0 : (pairRows.take 40).all q4 = true := by decide +kernel
theorem step4_1 : ((pairRows.drop 40).take 40).all q4 = true := by decide +kernel
theorem step4_2 : ((pairRows.drop 40).drop 40).all q4 = true := by decide +kernel
theorem double4 : fast roots z4.1 z4.2 d4 k4 2 = true := by
  change pairRows.all q4 = true
  apply joinRows 40 step4_0
  apply joinRows 40 step4_1
  exact step4_2

theorem tray4 : OddFour.Cells.check roots z4.1 z4.2 d4 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4 single4 double4
theorem pass4 : certifyFull roots z4.1 z4.2 d4 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray4,by decide +kernel⟩
theorem ready4 : readyFull (base roots) (OddTwo.Small.colour z4.1) z4.2 := wordFull lab tri pass4
def z5 : ℕ × Shade := ((recBits% 11 0xe03a8550650ca082501a022c2582b011120a412810c0122242480849052082444508810c214318520a01281c02502e0380680c), 0)
def d5 : Data := ⟨![[(2, 7), (3, 6), (4, 3), (5, 8), (6, 4)], [(2, 3), (3, 5), (6, 8), (7, 2), (8, 1)], [(4, 2), (5, 4), (6, 5), (7, 3), (8, 7)], [(1, 3), (2, 6), (4, 1), (7, 5), (8, 2)]], ![[[24], [72], [24, 260]], [[384], [20, 384]], [], [[20], [130], [20, 66]]]⟩
def k5 : Cache := ![(recBits% 11 0x7c2782f03e028bd16a2b43a86d0ca1742a84d08a0f41a82aab554aa14728d518a2944a8850ea19429e23c2780b596a29a530a594a290518a28b816c2d4570ac1562a8548a714a1f03c0680ce1942e85b0b41642c0560aa0c41802f05a0740d81a02604808810),(recBits% 11 0xf81f0145e8b515a1b43285d0aa1141e82aac554aa14728c516a2943a8650a78cf09e02d85acb414e296528a494828c2e05b0b515c2b4560aa1522a0538a614a1f03d8780d019c3305e0ba1702d85a0b21602b8560aa0c41782d03a0700d0130240440800f),(recBits% 11 0xf82f03e028bd16a294368650ba1542283505558aa95428e518a2d4528950ea19429e43c6780b59692d0538a694b292518a28b816e2d8570ad1542a4540a714a1f03d87a0f21a0338650bc1742e0590b015c2b0310600bc1701d03806c0d0190240440800f),(recBits% 11 0x1f05e07c0517a2d45286d0ca1741e83505558aa954aa851ca3144a8650a790f19e13c05b0b596a2d25a0a694c296524a414728c2dc5b0b415c2b0558a915029c5287c0f61e43c0680c81782e85b0b21602b0550600bc1702d03a0700d81902604808810)]
theorem table5 : correct roots z5.1 d5 k5 = true := by decide +kernel
theorem single5 : fast roots z5.1 z5.2 d5 k5 1 = true := by decide +kernel
def q5 := quick z5.1 z5.2 d5 k5 2
theorem step5_0 : (pairRows.take 40).all q5 = true := by decide +kernel
theorem step5_1 : ((pairRows.drop 40).take 40).all q5 = true := by decide +kernel
theorem step5_2 : ((pairRows.drop 40).drop 40).all q5 = true := by decide +kernel
theorem double5 : fast roots z5.1 z5.2 d5 k5 2 = true := by
  change pairRows.all q5 = true
  apply joinRows 40 step5_0
  apply joinRows 40 step5_1
  exact step5_2

theorem tray5 : OddFour.Cells.check roots z5.1 z5.2 d5 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table5 single5 double5
theorem pass5 : certifyFull roots z5.1 z5.2 d5 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray5,by decide +kernel⟩
theorem ready5 : readyFull (base roots) (OddTwo.Small.colour z5.1) z5.2 := wordFull lab tri pass5
def z6 : ℕ × Shade := ((recBits% 11 0x701600a8350251c09808c4960a0840a810c11813004808510920e2404488810c210310610c0148288460740e01302502a0380680c), 1)
def d6 : Data := ⟨![[(2, 8), (3, 3), (4, 5), (5, 4), (8, 7)], [(0, 0), (1, 8), (5, 6), (7, 7), (8, 4)], [(1, 4), (2, 7), (3, 2), (7, 8), (8, 6)], [(2, 3), (3, 4), (4, 8), (6, 2), (7, 6)]], ![[[24]], [[3]], [[258]], [[20]]]⟩
def k6 : Cache := ![(recBits% 11 0x1f07e07c0517a2d45686d0ca1742a84507a0d415562ab554aa14728d518a2d45289510a1d429e23c2780b616b2d45a0a714d29852ca514929051ca30b816c2d4570ac1542a4530a50f61e0340670ca1782e85b0b41642b0550620c01782d03a0700d81a0240440800f),(recBits% 11 0x1f05e07c0517a2d45686d0ca1542283d06558aa954a8e518a2944a8750c790f09e02d85acb51692d0538a694a292520a38b816e2d45a0ae15a2a8548a814c1f03d0790f01a0338650c81782e85c0b015c2b0310600b80e81c03606809811),(recBits% 11 0xf82f03e028bd16a2943685d08a0f41a82aac552aa14728c516a2543a8650a790f19e23c05b0b59692d0534a614b29251ca31451702dc5b0b415c2b4560ab1522a0538a614a1f03d8780ce1983205e0ba1702d8590b015c2b03005c0b40e81c03204c09011),(recBits% 11 0x1f07e0bc0f80a3145e8b515a1d43285d0aa1342283d06a0aaad552a851aa3145a8a510a1d431e43c4784f016c2d45a0a614b294524a31451702dc5b0b515c2b4560ab1522a0538a614a1f03d8780ce1942f05d0b61682c8580aa0c01782d03a06c0d0130240440800f)]
theorem table6 : correct roots z6.1 d6 k6 = true := by decide +kernel
theorem single6 : fast roots z6.1 z6.2 d6 k6 1 = true := by decide +kernel
def q6 := quick z6.1 z6.2 d6 k6 2
theorem step6_0 : (pairRows.take 40).all q6 = true := by decide +kernel
theorem step6_1 : ((pairRows.drop 40).take 40).all q6 = true := by decide +kernel
theorem step6_2 : ((pairRows.drop 40).drop 40).all q6 = true := by decide +kernel
theorem double6 : fast roots z6.1 z6.2 d6 k6 2 = true := by
  change pairRows.all q6 = true
  apply joinRows 40 step6_0
  apply joinRows 40 step6_1
  exact step6_2

theorem tray6 : OddFour.Cells.check roots z6.1 z6.2 d6 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table6 single6 double6
theorem pass6 : certifyFull roots z6.1 z6.2 d6 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray6,by decide +kernel⟩
theorem ready6 : readyFull (base roots) (OddTwo.Small.colour z6.1) z6.2 := wordFull lab tri pass6
def z7 : ℕ × Shade := ((recBits% 11 0x3806a0d4094504a08c10815025882c34428810520640a810c11802464248310512424444085108180290500941242404604c0900a80f), 4)
def d7 : Data := ⟨![[(3, 7), (4, 0), (5, 2), (7, 6), (8, 8)], [(0, 1), (3, 6), (4, 2), (5, 7), (7, 0)], [(1, 3), (2, 8), (4, 6), (6, 0), (7, 5)], [(2, 3), (3, 2), (5, 0), (6, 7), (8, 1)]], ![[[384], [18, 384], [24, 384]], [[24], [129], [24, 129]], [[20], [20, 66]], [[260]]]⟩
def k7 : Cache := ![(recBits% 11 0xf81f0145e8b515a1942e85508a0f415562aa552a394628b514a2543a863c878cf09e02d65a8b494e29a52ca514928e518a28b816a2d0570ad1562a8548a814c2943e07b0f41a0338660c81782e85c0b21602b8550620c01782e03a0700d0190240440800f),(recBits% 11 0xf83f03e028c516a2b4528750da1942a84507a0caad552a851aa3145a8a50ea18f21e23c2780b616b2d45a0a714d296528a494828e2e05b0b415c2b0558a914e2983e07b0d019c328640bc16c2d0590b01581883005e0740e01a02604808810),(recBits% 11 0x1f07e0bc0f80a3145e8b514a1d43685d09a0f41a82aab554aa546a8c516a2143a8650a788f09e02d85a8b414e29852ca494628a2e05b8b415c2b4560ab1522a0538a60f81ec3c8780ce1902f05d0b61642c0560aa0c01782e05a0740e01b03204c09011),(recBits% 11 0x7c1f82f0145a8ad0da1942e85508a0d415562ab554a3946a8c516a2944a8750ca14f21e13c05b0b516829c530a514928e518a28b816e2d4568ab1542a4540a60f61e83c0680ce1983285e0b816c2d0590b015c2b0550620c01782d03a0700d8130240440800f)]
theorem table7 : correct roots z7.1 d7 k7 = true := by decide +kernel
theorem single7 : fast roots z7.1 z7.2 d7 k7 1 = true := by decide +kernel
def q7 := quick z7.1 z7.2 d7 k7 2
theorem step7_0 : (pairRows.take 40).all q7 = true := by decide +kernel
theorem step7_1 : ((pairRows.drop 40).take 40).all q7 = true := by decide +kernel
theorem step7_2 : ((pairRows.drop 40).drop 40).all q7 = true := by decide +kernel
theorem double7 : fast roots z7.1 z7.2 d7 k7 2 = true := by
  change pairRows.all q7 = true
  apply joinRows 40 step7_0
  apply joinRows 40 step7_1
  exact step7_2

theorem tray7 : OddFour.Cells.check roots z7.1 z7.2 d7 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table7 single7 double7
theorem pass7 : certifyFull roots z7.1 z7.2 d7 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray7,by decide +kernel⟩
theorem ready7 : readyFull (base roots) (OddTwo.Small.colour z7.1) z7.2 := wordFull lab tri pass7
def batch : Palette := [z4, z5, z6, z7]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready4
  · exact ready5
  · exact ready6
  · exact ready7
end EFL13M33Three.QuadNine.OddFive.Cells.Y2.B4
