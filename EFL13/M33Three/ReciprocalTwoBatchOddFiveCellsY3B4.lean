module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y3.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [25, 112, 162, 324, 392]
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

def z4 : ℕ × Shade := ((recBits% 11 0x711621a2520e0540880d01602303512a212021140c810e0922242480829041442484889010819c29050094124240300520680c80e), 7)
def d4 : Data := ⟨![[(3, 3), (5, 5), (6, 6), (7, 4), (8, 1)], [(0, 6), (2, 8), (3, 0), (6, 5), (8, 2)], [(0, 2), (1, 1), (4, 3), (5, 6), (7, 0)], [(1, 8), (2, 3), (4, 4), (5, 0), (6, 1)]], ![[[40]], [[5], [5, 258]], [[33], [144], [33, 272]], [[66], [20, 66]]]⟩
def k4 : Cache := ![(recBits% 11 0x368ed15a0aa754aa8d50a1b43285508a0f41a82bc4782f01692d15a0a614b295528a2543a852d85acb494e29a52ca5149290518660ca1702dc5b0b415029c528680ce1983205e0ba1702d85a07e0f81e83606a0d01982204207c0f01d03806c0d0190260440800f),(recBits% 11 0x6d1da2b4154ea8d50a1942e85508a0f419e23c2780b5169ad25a2b414ba96528a2543a862d85a4b414e296528a494728c330658c91902e05b8b61682a4540a714c1a0330640bc1742e05b0b41001f83c06a0cc190220420800e81c02604808810),(recBits% 11 0x3692d15a1b4154ea8d50a1d4368650aa1342283d06786f09e0bc05a6b414ba9652aa2143a862d85acb51692d0534a614a292520a30cc194324640b816c2d45a0a914e1a0338650c81782e85a0800fc1f03c06c0d41a0220400780e01b03404c09011),(recBits% 11 0x6d25a2b43552a8d50a1d4368650ba1342283d06a0af0de13c15a6b456829852ea594a289510a1d432852d65a8b496829852ca414728a330648c81702d85a0a714c294340670c81782e85b07e0f81e03606a0d0198220420800e81b03204c09010)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x711620a254464148190110a03b025109052021140c814e09212404288490814428449085108198328640960cc150190300500700c), 7)
def d5 : Data := ⟨![[(0, 4), (2, 5), (3, 2), (4, 6), (6, 1)], [(1, 6), (4, 1), (5, 0), (6, 5), (8, 2)], [(1, 2), (3, 0), (5, 5), (6, 8), (8, 3)], [(0, 2), (3, 1), (4, 5), (5, 8), (7, 0)]], ![[[5], [5, 40]], [[258]], [[72], [258], [3, 72]], []]⟩
def k5 : Cache := ![(recBits% 11 0x1b4968ed15a1b41552a9551a1d4368650ba1542684507a0cf0de13c15a8b4968ad0530a5d4a28950ea18b59692d0534a614b294520a3946198324640b816e2d8548a814e298340660c81782e05b0b41001f83c06c0d4198220420800f01c03604c09011),(recBits% 11 0x368ed0da0aa754aa850da1742283d06a0af11e13c1780b5169ad25a0a5d4b295528a254428750c5b0b51692d0538a614b292518a28cc1963245c0b716a2d0548a814c294340670c81782e85c0800fc1f03d0780d81a8340660881082003e0740e01b03204c08810),(recBits% 11 0x368ed0da0aa754aa8d50a1b43283d06a0af11e13c1780b4d692d15a0a614ba9652aa254428750ca14b516829c530a594928e514660cb1902e05b8b51682a0530a50d019c330640bc1702d84007c0f01b0350680841001f03a0700d81a03204c09010),(recBits% 11 0x6d25a2b43682aa553aa354286d0ca1742a84d07a0cf0de13c1780b4d68ad052ea594aa8850ea18b616b2d45a0a714d29852ca514828e518660ca1902e05b0b51682a4538a60ce1943205e0b61682003e0780d81a8340640881082003e0780e81c03604c09010)]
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
def z6 : ℕ × Shade := ((recBits% 11 0xe23a2520a40c8081101a02b01514a2120a40424845081c0242480838a2142244480850cc194320520a01281481a0320500680c), 0)
def d6 : Data := ⟨![[(0, 5), (2, 8), (3, 1), (7, 4), (8, 2)], [(0, 4), (4, 6), (5, 8), (6, 5), (8, 3)], [(1, 8), (2, 2), (3, 5), (5, 4), (6, 6)], [(3, 4), (4, 2), (6, 7), (7, 1), (8, 5)]], ![[[5], [5, 192]], [[65], [257], [65, 144]], [[6], [10], [40]], [[192]]]⟩
def k6 : Cache := ![(recBits% 11 0xda3b45686d0553aa5546a850da1742a84507a0cf09e0bc05a8b4968ad0530a594a28950ea18b616b2d25a0a714d29852ca514929051c660cb1923205c0b716c2d0540a714c1a0338660bc1702d85a0800fc1e0350660c8110210400780e81c02604808810),(recBits% 11 0xda3b43682a9d52aa14368650ba1542283bc4784f05e02d35a4b414c29752ca554a289510a1d4316a2d25a0a714c296528a494619832c640b716a2d0548a814c1a0330640bc1742e04007e0f81e83c06c0d41a0330640881082003c0740e01b03404808810),(recBits% 11 0x1b4968ad0da0aa954ea9551aa143a86d0ca1742283d06a0af0de13c05a8b4d692d15a0a614ba96528a254428750ca14b59692d0534a614b29051ca30c91902e05b0b415229c528680ce1902f05c0b61001f83c06c0d41082003a0700d81902604808810),(recBits% 11 0x1b47686d0553aa55428650ba1542283d06a0af11e02d45a4b414c295528a2543a8650a5b0b596929c534a594a292520a314519832c650c91702dc5b0b51682a4540a714a19c330640bc1742e04007e0f81e83606a0d01102104007c0f01d0360680c8130240440800f)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x1a254468848188502604406808c098028a4849050820540870c90920212418828a010c214420650a4140250490900c8150280340640b80c), 3)
def d7 : Data := ⟨![[(1, 8), (3, 7), (5, 6), (6, 0), (8, 1)], [(3, 8), (4, 0), (6, 1), (7, 2), (8, 6)], [(2, 2), (3, 6), (6, 4), (7, 7), (8, 8)], [(0, 4), (1, 0), (4, 1), (5, 5), (7, 8)]], ![[[40], [40, 66]], [[144], [40, 144]], [[12]], [[3], [3, 192]]]⟩
def k7 : Cache := ![(recBits% 11 0xda3b43682a9d52aa354286d0ca1742283d06a0af11e13c1780b5169ad15a0a5d4b295528a254428750ca14b616a2d0538a614b292518a28cb1902e05a8b41522a0528680ce198328640bc1742e04007e0f81e03606a0d01102103e0740e01b03404808810),(recBits% 11 0x368ad0da0aa754aa850da1942e85508a0f41a82bc4782f01692d0530a554a28950ea194296c2d65a4a714b294520a314519832c648b816e2d85a0a915029c530a50d019c330640bc1742e05a0800fc1f03d06c0d41a0330420800f81e03a0700d81a0260480800f),(recBits% 11 0xda3b45686a9d51aa14368650ba1542283d06a0af11e0bc05a8b496829852ca5544a8750ca14b616b2d0538a694b292520a28cc196328640b816e2d85a8a914e298528680ce1983285e0b816c2d04007e0d81a8340640881082003806c0d0130240440800f),(recBits% 11 0x6d25a2b43682aa553aa343a86d0ca1542683d06784f05e02d35a2b414ba95528a2143a862d85acb51692d0538a694c294524a414728c330648c81702d85a0a914e298340650c81782e85a0800fc1f03d06c0d0190220420800f01c03606809812)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y3.B4
