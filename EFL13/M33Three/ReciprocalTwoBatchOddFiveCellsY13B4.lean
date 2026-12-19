module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y13.B4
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

def z4 : ℕ × Shade := ((recBits% 11 0x381a50ca082102d88a884849011122130648890920212420831041843046009210a18c290510921142202a0500900d01903005c0700d), 1)
def d4 : Data := ⟨![[(3, 2), (5, 0), (6, 4), (7, 8), (8, 7)], [(1, 4), (2, 3), (5, 5), (7, 7), (8, 6)], [(0, 7), (3, 4), (5, 6), (7, 0), (8, 5)], [(0, 0), (4, 4), (6, 6), (7, 3), (8, 2)]], ![[[72], [96]], [[6], [36], [36, 136]], [[136], [65, 136]], [[17]]]⟩
def k4 : Cache := ![(recBits% 11 0x1a2f45a8ad14a1942e852d45a4b45682ac554aa4f21e02d65a4a714d296528a494828c514798f21e02e05b8b41522a05387c0f41e4340670cc1943205e0ba1702d8590b015c2b0550800fc1f03606a0d0198310600bc1702104007c0f01d0360680c8130240440800f),(recBits% 11 0xd17a2d45286d0ca16b5168ad0554aa5541e43c6784f016c2d45a4b414e29a530a494828c5147a0f11e02e05b8a91502985287c0f61e83c8780ce1983205e0ba1702d8590b015c2a84007e0f81e03606a0cc1883005e0b8168220400740e01b03204808810),(recBits% 11 0x68bd16a2b45286d0ca17429692d15a0ab1541e43c6784f016c2d65a8a714d29852ca514828e5187a0f31e22e05b8b41522a05307c0f61e83c0680ce1943205e0ba1702d85a0b21602b8560800f81e0350680c81883005e0881082003e0740e01b03404c09010),(recBits% 11 0x1a2f45a8ad14a1b43285d0a5a8b49682ac552aa0f21e33c2780b616b2d25a0a714b294524a41461e83cc790f01702dc5b0b415029c5307c0f61e83c0680ce1902e85c0b41642b84007e0f81e83606a0d0198320620c01782e0440841001f03c0740e01b03404c09010)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x350250ca082502a04312620a2944a88482901101812444849010a2124186109310c214310600a211c190310560940c01602a0500680c), 1)
def d5 : Data := ⟨![[(3, 4), (4, 6), (6, 0), (7, 8), (8, 2)], [(1, 4), (3, 0), (4, 7), (7, 2), (8, 6)], [(0, 5), (2, 3), (5, 0), (6, 8), (7, 6)], [(1, 2), (2, 0), (5, 5), (7, 4), (8, 7)]], ![[], [[18]], [[33], [36]], [[258], [260], [96, 260]]]⟩
def k5 : Cache := ![(recBits% 11 0x1a2f45a8ad0da1942e852d45a4b41562aa55278cf09e02d85acb494e29a528a494828c3d0798f21702d85a8b41522a0538a50f81ec3d0670cc1902f05d0b41642b8550800fc1f0360680cc1802f05c0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0x345e8b515a1b43285ad45a2b41562aa550790f11e13c05b0b596829a530a594929051ca30f41e63c45c0b716c2d45a0a814e2985287c0f61e0340650c81782e8590b01582a83f07c0f01b0350680c41782d0440841001f03a0700d01902604808810),(recBits% 11 0x1a3145e8b514a1d4368650b5a6b49682ab554aa5541e43c2780b616a2d25a0a614b294524a39461e83cc788f01702d0540a60f81ec3d0790d019c330640bc1742d85a0b215c2b03f07c0f01b0340660c81883005e0b8110210400780e81c03604c09011),(recBits% 11 0x68b514a1b42d6a2d25a2b41562aa552aa0f21e33c25acb51692d0538a694c296524a394628a3d0788f01702dc5a0a91502985287c0f61e43c0680ce1982f05d0b81642c0570ac1542003f07c0f01b0350680cc1883005e0b8110210400700d81902604808810)]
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
def z6 : ℕ × Shade := ((recBits% 11 0x702d429452865041282102d89a89510901112203004889090620a410608861081482884a09011c190290480680c81802a0500700d), 5)
def d6 : Data := ⟨![[(1, 1), (2, 2), (5, 8), (6, 3), (7, 4)], [(0, 4), (4, 7), (5, 6), (6, 2), (8, 0)], [(0, 0), (1, 4), (3, 3), (7, 6), (8, 1)], [(2, 1), (3, 8), (5, 4), (7, 0), (8, 3)]], ![[[96], [12, 96]], [[48], [65], [36, 65]], [[3], [9]], [[12], [36], [36, 258]]]⟩
def k6 : Cache := ![(recBits% 11 0x68c517a2d4528750da16b4d692d1556aa954aa83c8784b616a2d25a0a714c296524a394628a3d0798f01702dc5a0a91502985287c0f61e83c8780d019c330640bc1742e05b0b21602b05507e0f81e03606a0d01883005e0b8110210400740d81902604808810),(recBits% 11 0x1a2f45a8ad14a1b43285d0a5a8b4d692d0558aad552a9550790f09e02d85a4b414c296528a49471e83c05b8b51682a4540a60f61e83c0680ce1902f05d0b81682c8580ae1001f83e07a0d81a0330640c41802f05c0881082003c0740e01b03404c09010),(recBits% 11 0x1a2f45a8ad14a1b432852d25a2b41562a955078cf11e13c05b0b496829c534a614929051ca30f41e63c8788f01702dc5b0b51522a0538a60f81ec3c8680cc1943205e0ba1702d0590b015c2b04007e0f01b0350640c0170220420800f01d03806809811),(recBits% 11 0x345e8b515a1b432852d45a4b45562aa550790f19e12d85acb516829c530a594a292520a394628a3d0798f11e02e05a8a91502985287c0f41e0340670cc1942f05d0b816c2d0590b015c2a84007e0d81a8340640c41802f0440841001f03806c0d0130240440800f)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x703604a8550650c12816c414524148088c9110a212420838c3124240420620c0124230450880c8188300520a0130250340640a814), 8)
def d7 : Data := ⟨![[(0, 2), (3, 0), (6, 5), (7, 7), (8, 1)], [(3, 1), (4, 4), (5, 7), (7, 2), (8, 0)], [(0, 4), (1, 1), (6, 2), (7, 6), (8, 3)], [(1, 5), (2, 2), (6, 3), (7, 0), (8, 7)]], ![[], [], [], [[66], [20, 66]]]⟩
def k7 : Cache := ![(recBits% 11 0x345e8b515a294368650ba14b51692d15a0ab1552a83c878cf016c2d65a0a714b294524a41461e83cc790f11e02e05b8b51682a0538a60f81ec3c0680ce1983205e0ba1702d8590ae1582003e0780d81a8340640c41802f0440841001f03c0740e01b03404c09011),(recBits% 11 0x345e8b514a1b43285d0a5a8b49682ac554aa4f19e13c05b0b596a29c534a594a292520a394628a3d0798f01702dc5a8b41522a05307c0f61e8338660c81782e05a0b21602a84007e0f41b0350680cc1883005e0b81102104007c0f01d03806c0d0190240440800f),(recBits% 11 0x1a2f45a8ad0da19429692d15a0ab1552a9550790f19e13c05b0b596929c534a51492905187a0f31e43c4780b816e2d85a8b41522a05387c0f61e83c8780d019c330650c81782e85a0b21602b8560800fc1f03d0780d41a0320620bc170220400780e01b03404c09011),(recBits% 11 0xd17a2d45286d0ca16b5168ad0558aa954aa83c8784f016c2d65a4b414d296524a414628a3d0798f21e23c05c0b716c2a4540a714c2943e07b0f41e4340660c81782e85c0b015c2b05507e0f81e03606a0cc1883005e0b8168220420800e81c03204c08810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y13.B4
