module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y4.B8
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

def z8 : ℕ × Shade := ((recBits% 11 0x705d0684304a08b8170090511220420819029422804889090a21242051892110218428840e41c43804a092110150250480640b014), 6)
def d8 : Data := ⟨![[(3, 0), (4, 4), (5, 2), (6, 1), (8, 3)], [(1, 3), (3, 1), (4, 8), (7, 7), (8, 5)], [(4, 3), (5, 5), (6, 8), (7, 4), (8, 1)], [(0, 8), (2, 3), (6, 2), (7, 0), (8, 7)]], ![[[264], [17, 264], [80, 264]], [[136]], [[80], [80, 132]], [[68], [33, 68]]]⟩
def k8 : Cache := ![(recBits% 11 0x695d29a2f45a8ad145a8b4d682ac556aa954a9852ca554a289510a1d43285328648c816c2d45a4ac1562aa538a614b294330658c91702dc5a0ae1562a8548a814c2942f05d0b81682c8570aa0d81a8340600bc1702204207c0f01d03806c0d01902604808810),(recBits% 11 0xd2ba554a28bd16a2b4516a2d15a0aa95429852ca5144a8750ca14c99913205b0b596a2d0560ab9562aa550a714c296330658c81702dc5b0b51682b8568ac15229c530a50bc1742d8590b01541b0350680c41802f0440841001f03806c0d01902604808810),(recBits% 11 0xd2ba554a694517a2d4568a2d45a4b45562aa550a594aa94512a1d4328532864cb616b2d25a0ac1572aa550a714d296528660cb1902e05b0b415a2b0550a915029c5285e0ba1702d8580ae1581b0340660c81883005e0b81102104007c0f01d03806c0c8130240440800f),(recBits% 11 0x695d29a5145e8b5145a8b45682ac554aa55429852ca5144a8750c650c99913205b0b59692d0560aa14d296528660cb1943245c0b716c2d0570ad1582ac550a814e2982f05d0b816c2d0590b015c2b03606a0d0198320620c0178220420780e81c03604c08810)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x1c1141611420826e09c02414808850921140e50c9092021428c4908910c214390710e0128248460480680c0150280380680c), 8)
def d9 : Data := ⟨![[(2, 1), (4, 5), (5, 7), (7, 0), (8, 3)], [(2, 2), (3, 4), (4, 1), (6, 6), (8, 7)], [(0, 0), (3, 6), (4, 2), (6, 1), (8, 4)], [(0, 5), (1, 3), (5, 1), (7, 4), (8, 6)]], ![[[144], [36, 144]], [], [[9], [17], [17, 72]], [[33], [33, 66], [33, 144]]]⟩
def k9 : Cache := ![(recBits% 11 0x1a574aa94517a2d455692d0558aa954aa8530a594aa8950ea1942994326648c816b2d45a4b41582ac554a714d29852ca50cc196324640b816e2d4570ad1562a8548a814c2942f05d0b81682c8580ae1541b0340660c81883005e0b8110210400700d81a0260480800f),(recBits% 11 0xd2ba554a28bd16a2ab5169ad15a0ab155aaa530a594aa89510a1d43285328644c816c2d45a0ac1562aa538a614a19832c650c81702dc5b0ae15a2b0558a914e2985285e0b61682c8580aa0d81a8340640c41802d0440841001f03a0700d81a0240440800f),(recBits% 11 0x1a574aa94517a2d4568a2d45a6b45682ac556aa14c29752ca5144a8850ea18ca1913205b0b51682b0558aa94c296528660cb1943205b8b616a2d0570ad1562a8548a814e1782e85a0b01581b0350680c4178220420800f81e03a0700d81a02604808810),(recBits% 11 0x34ae95529a2f45a8ad145a8b49682ac554aa55429652aa5144a8750c650c9992322640b616b2d45a0ac1572ac554aa14e298528660cb1923205c0b51682b8568aa1502982e85c0b41642b85606c0d41a0320620c0170220420800e81c03604c09011)]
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
def z10 : ℕ × Shade := ((recBits% 11 0x1c15826834228410460838270090d1121040c815021412804808890b14224c450851081c838870090118220290500580a80d), 3)
def d10 : Data := ⟨![[(1, 5), (5, 7), (6, 6), (7, 0), (8, 8)], [(0, 8), (2, 5), (4, 2), (6, 7), (8, 1)], [(1, 7), (3, 6), (4, 4), (6, 0), (8, 2)], [(0, 1), (2, 4), (3, 8), (4, 6), (8, 7)]], ![[[66], [66, 129]], [[17], [68], [17, 72]], [], [[5], [5, 264]]]⟩
def k10 : Cache := ![(recBits% 11 0x1a574aa94d17a2d4568a2d25a2b41562aa552aa14c29652aa5144a8750a650c99913205b0b59692d0560ab9552a8534a58cc196328640b716c2d0570ad1582a4540a714a1782e85c0b61642c0570ac0d81a8340660c41782e05a0881001f03a0700d01902604808810),(recBits% 11 0x34ae95528a2f45a8a2d45a6b45562ab554aa55429752ca5144a8750c650c89902d45a4b41582a8538a614b19832c648c81702dc5b0ae15a2b0558aa1522a0538a60ba16c2d0590b00d81a8340660c81883005e0b8110210400780e81c03604c09010),(recBits% 11 0x695d2aa5145e8b515a28b5169ad15a0ab155aa8530a5d4b295528a254428750c650c89902d85a8b41562aa550a714c29632c650c81702dc5b0b51682b8568ab1522a0538a614a1782e85b0b21602b05506c0d41a03105e0b41102003e0740e01b03204808810),(recBits% 11 0x34ae94d28a2f45a8a2d45a2b41562ab550a614ba96510a1d43194324644c816c2d65a4ac1572ac550a714d296528660cb1923205c0b71682b8568ac1542a4540a714c1782e05b0b215c2b03606a0cc190310600b8110210400780e81b02604808810)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x38228350598530210c20822e09c0b8048490511220422840a09402444488810b124244450850e61282484808c0a41201602a0500680c), 5)
def d11 : Data := ⟨![[(2, 1), (5, 8), (6, 2), (7, 4), (8, 7)], [(3, 6), (4, 2), (5, 1), (6, 0), (8, 8)], [(2, 4), (4, 1), (5, 3), (7, 8), (8, 0)], [(1, 6), (4, 0), (6, 1), (7, 2), (8, 4)]], ![[[260], [34, 260]], [[40], [40, 260]], [[132]], [[144], [72, 144]]]⟩
def k11 : Cache := ![(recBits% 11 0x34ae95529a5145e8aad45a4b45682ac554aa55429852ca5544a8750ca14ca193322640b61692d0560ab95529c534a50cc196328640b816e2d8570ac1542a4540a50ba1702d85a0b215c2b05506c0d4198320620c01782e0440841001f03806c0d0130240440800f),(recBits% 11 0x34ae95529a2f45a8a2d45a6b49562ab554aa54c29752ca554a28950ea1942994324640b616a2d2560ab1552a8530a594a1983245c0b716a2b8568ab1542a4540a50bc1742e05a0b21602b85506c0d41a0310600b81102003e0780e81c0360680c8130240440800f),(recBits% 11 0xd2ba534a28bd16a2ab51692d0558aa954aa8530a5543a8650a650c99902d85acb51692b055cab15529c530a594a196324640b816e2d4570ad1562a4540a614a1782e85c0b41642c05706c0d41a0330640c41802f05a0841001f03a0700d81a0260480800f),(recBits% 11 0xd2ba554a694516a2b4516a2d2558aa954aa8530a594aa94512a1d42994326640b59692d0560ab9552a8538a694b19832c650c81702dc5b0b515a2b0558a914e2985285e0ba1702c0570aa0d81a0330620c01702d0440841001d03806c0d01902604808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y4.B8
