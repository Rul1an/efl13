module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y4.B4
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

def z4 : ℕ × Shade := ((recBits% 11 0x7054c084508610411820e05c0242482881029422825009111222042c518921222183884a0901142202a0520981201a0320600b80c), 3)
def d4 : Data := ⟨![[(0, 6), (4, 0), (5, 5), (7, 7), (8, 8)], [(1, 2), (4, 4), (5, 7), (6, 1), (8, 6)], [(0, 7), (2, 4), (4, 8), (7, 5), (8, 2)], [(3, 0), (5, 2), (6, 6), (7, 8), (8, 5)]], ![[[144], [40, 144]], [[80], [10, 80]], [[5], [129]], [[40], [40, 68]]]⟩
def k4 : Cache := ![(recBits% 11 0x34aa94d28a2f45a8ad145a8b49562aa552aa14c296528a2543a86328648c816c2d65a8b49682b055caa95429a530a594a196324640b816e2d4570ad1542a4540a60bc1742d0590b015c1b0350680cc1883005c0881001f03c0700d81a02604808810),(recBits% 11 0x695d29a5145e8b515a28b4d692d0558aa954aa8530a5d4b295528a254428750c650c816c2d45a0ac1562aa550a714c296330658c91902dc5a8b415c2b4558a91502942f05d0b81642c0570aa0d41a0330620c01782e05a0881081f03a0700d81a03204c08810),(recBits% 11 0x34ae95529a2f45a8a2d45a2b41562aa552aa14c296528a1d43194326644b616b2d45a0ac1562a8538a694b294330658c91902e05b8b61682b8568ac1562a8548a814e1782d85a0b21602b03606a0d0198320620bc170220420800e81c02604808810),(recBits% 11 0xd2ba554a68bd16a2b4516a2d15a0ab1552a9530a594aa8950ea14ca193322640b616b2d255caa95429c52ca50cc1942e05b8b415c2b4560a915029c5285d0b816c2d0590b015c2b05506c0d41983005e0b81102104007c0f01d0360680c8130240440800f)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x1c1582704506a0b30a60423824e0d20a22442845081422424808810a210288488840901142202904c0941201a0320580a00e), 5)
def d5 : Data := ⟨![[(2, 8), (4, 6), (5, 7), (7, 4), (8, 3)], [(2, 7), (3, 1), (4, 8), (5, 6), (6, 0)], [(0, 8), (1, 3), (6, 7), (7, 1), (8, 0)], [(1, 8), (4, 7), (5, 3), (6, 2), (8, 1)]], ![[[132], [260]], [[68]], [[129], [72, 129]], [[18], [18, 36], [18, 72]]]⟩
def k5 : Cache := ![(recBits% 11 0x695d2aa5345a8aad45a4b41562aa550a594aa8950ea1942994324640b596a2d25a0ac1572ac554a714d29852ca50cc1923205c0b716a2b8568ab1542a4540a614a1782e85c0b41602b85506c0d41a0330640c41802e05a0881082003a0700d81a0260440800f),(recBits% 11 0x1a594ae94518a2f45a8aad45a6b45682ac554aa14c29752ca554428750ca14c99913205acb51682ae558a694c296528660ca1902e05b0b51582ac550a914e2942f05d0b41642c0560aa0d81a8340640c41802f0440800f81d03806c0d0130240440800f),(recBits% 11 0xd2ba554a68bd16a2b4516a2d25a2b41562aa552aa14c296528a1d43194326644c816c2d65a0ac1552a8538a694a19832c650c91902e05b8b616a2d0568ac1542a4538a60bc1702d0590b015c1b0350680c81883005c0881082003c0740e01b03404c09011),(recBits% 11 0x695d2aa5345e8b515a28b51692d0558aad552a9550a614ba95528a254428750ca14ca1923205b0b49682ac554aa14e29852c660cb1923205c0b51682b8568ab1502985285d0b81642c05506c0d0198310600bc168220420800f81d03806c0d01902604808810)]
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
def z6 : ℕ × Shade := ((recBits% 11 0xe08a0f30a08a4248288910a20426815021412804889091021428048890114220428720e0124230450880ac1301a0320600700d), 0)
def d6 : Data := ⟨![[(0, 1), (1, 3), (3, 2), (6, 5), (8, 6)], [(3, 3), (5, 6), (6, 7), (7, 4), (8, 5)], [(2, 4), (4, 8), (5, 7), (7, 5), (8, 3)], [(0, 5), (4, 1), (5, 8), (7, 2), (8, 7)]], ![[[3], [72], [72, 129]], [[72], [136], [34, 136]], [[36], [132], [36, 144]], [[17], [33], [17, 132]]]⟩
def k6 : Cache := ![(recBits% 11 0xd2ba534a28bd15a28b4d692d15a0ab155aa9550a614ba9652aa5144a8850e650c91902d25a0ac1562aa538a614a19832c648b816e2d85a0ae1582a8548a814c1782e85a0b21602b85606c0d4190310600b8110210400780e81c03606809011),(recBits% 11 0xd2ba554a68bd16a2b4516a2d25a0ab154a9852ca554a28950ea18ca1933225b0b59582ae554aa14e296528660cb1942e05b8b615a2b0550a915029c5285e0ba1702d85a0b21602b05506c0d41a0330620bc1702204207c0f01d03806c0d0190260480880f),(recBits% 11 0x695d2aa534a28bd16a2ab51692d0558aa55429852ca1d43285326648c816c2d65a8b49682b055cab15529c534a614b19832c648c816e2d4570ab1542a4540a614a1782e85c0b41642c05506c0d41a0320620c01782e0440840f81d03806c0d0130240440800f),(recBits% 11 0x695d2aa534a28b515a28b51692d0554aa55429852aa5144a8750c650c99923205b0b596a2d25a0ac1572ac550a714d29852ca50cc1963205c0b716a2d0570ad1562a45305e0b81682c05706c0d4198320620c01782e0420800f81e03a0700d81a02604808810)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x382b04cc284104a083804849011122144081ca09402464488890a21028850091120224430850e212c230450880980d0190300500680c), 5)
def d7 : Data := ⟨![[(2, 8), (4, 6), (5, 7), (7, 2), (8, 3)], [(3, 3), (4, 1), (5, 8), (6, 2), (7, 4)], [(0, 2), (1, 1), (5, 0), (6, 4), (8, 7)], [(2, 4), (3, 6), (4, 0), (7, 3), (8, 8)]], ![[[36]], [[72], [80], [80, 129]], [[34]], [[132], [72, 132], [132, 264]]]⟩
def k7 : Cache := ![(recBits% 11 0xd2ba554a694517a2d4556a2d25a0ab154aa8530a594aa8950ea18c99923205b0b596a2d2560ab95629c534a614b294330658c91902dc5a8ae1562a8548a814a1782e85c0b21602a83606a0d0198320620c01782e05a0881081f03a0700d81a0240440800f),(recBits% 11 0xd2ca574aa8c517a2d4568a2d35a4b4155aaa552a5d4b295528a2143285328648b61692b0558aa95429c530a594a19832c648b816e2d4570ab1542a4540a614a1782e85a0b21602b85506c0d41a0330600bc170220420800f81e03a0700d81902604808810),(recBits% 11 0x695d2aa5145e8b515a28b5169ad25a2b4155aaa552aa14c29752aa5144a8850ea18ca192322640b616a2d25a0ac1562aa550a714c294330658c91902e05b8b51682b8568a91502982f05d0b81682c0570ac0d81a8320620bc170210400780e81c03604c09011),(recBits% 11 0x1a574aa94517a2d4556a2d15a0ab1552a8530a5543a8650a650c89902d65a8b41582ae558a714d29852ca50cc196328640b816c2d4570ad1582ac550a915029c5285d0b61682c8580ac1541b0350640c41802f0440841001f03a0700d81a0260440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y4.B4
