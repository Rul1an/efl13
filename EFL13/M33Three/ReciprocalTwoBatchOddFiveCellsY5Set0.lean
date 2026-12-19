module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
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

def z0 : ℕ × Shade := ((recBits% 11 0x390b20d818450820540981101602282502a011521040c810a1133212420831051882444808a112188308600a20940d01802c0540a00f), 0)
def d0 : Data := ⟨![[(0, 4), (1, 2), (2, 6), (3, 1), (4, 3)], [(3, 3), (5, 5), (6, 1), (7, 2), (8, 4)], [(1, 1), (3, 6), (5, 4), (6, 7), (7, 8)], [(2, 4), (4, 5), (5, 8), (7, 3), (8, 1)]], ![[[9], [20], [9, 36]], [[264], [132, 264]], [[34], [160]], [[36], [132], [36, 264]]]⟩
def k0 : Cache := ![(recBits% 11 0x69652aa534a28c517a2b4528750da1942a84507a0cf11e1bc2782f0192323644c859029852aa5144a8850ea18c9992322534a614a292520a30cc194324640b716a2d0570ad1541e83c8780ce1902e85c0b40c4178220420780e81c03404c09011),(recBits% 11 0x34ae95517a2d4568a50da1942e85508a0f419e23c1780c9191320530a554a28950ea14c9991320538a694b292520a314519832c650b816e2d8570ad1582a83e07b0f41e4340660ca1902f05d0b816c2d03105e0b8110210400780e81c0360680c8130240440800f),(recBits% 11 0x69652ba554a28c517a2d4568a50ea1942e84d08a0f41a82bc2782f0190b2052ea594aa8850ea1942994322640a714c296524a394519832c640b816e2d45a0ae15a1f03d0780d019c330650c81782e85c0b60c41802f05a0881082003e0740d81a03204808810),(recBits% 11 0x695d2aa5145e8b515a1b43285d0aa0f41a82bc4784f05e0324642c814b295512a1d42994326648a714c296528a494828e518a28cc196324640b816a2b8568ab1541f03d87a0f01a0338660bc1742e05a0620c01782e05a0881082003a0700d81a0260480800f)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x1c859072058184508208c1081501141a2a452845032042844cc8410620a28049090112220308600a41442482604a0900b00f), 3)
def d1 : Data := ⟨![[(1, 7), (3, 2), (5, 4), (6, 5), (8, 6)], [(0, 2), (1, 5), (2, 1), (4, 8), (6, 7)], [(3, 4), (4, 5), (5, 7), (7, 1), (8, 0)], [(2, 7), (3, 0), (4, 1), (7, 4), (8, 8)]], ![[[258], [264]], [[3], [18], [66]], [[40], [264], [160, 264]], []]⟩
def k1 : Cache := ![(recBits% 11 0x1a554a28bd16a2b45286d0ba1141e83505788f09e0bc0648c8d90b20530a5d4b294512a1d43285328644c814e29852ca394628a330658c81702d45a0ae15a2ac3e07b0f41e0338660ca1902f05d0b80c41802f0440841001f03a0700d01902604808810),(recBits% 11 0x1a594ae95528a3145e8ad14a1d4368650aa13422833c3784f05e0324644c859029852ea5544a8850e648c899029a528a414728c330658c91902e05b8b415c2b4560aa0f81e83c8780d01943205e0b80c01782e0440840f01d03806809811),(recBits% 11 0xd2ba5545e8b515a294368650ba0f41a82bc2782f0192321640a614b295528a2543a8532864cc914e29852ca514929051ca31451983245c0b71682b8568ab1541f03d87a0d019c330640bc1742e05a0620c01702104007c0f01d03806c0d0130240440800f),(recBits% 11 0x1a574aa94517a2d4568650ba1542283505788f09e0322642c814c29652aa2543a8650a650c899029c534a594a292520a394628a330658c81702dc5b0b515c2b4560ab1541f03d8780d019c3285e0ba16c2d0310600bc110210400740d81a0240440800f)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x1c8760ac041282302603405808c0980a804548a514211420504a013120e318508a0116188300500941241201a02c0500680c), 5)
def d2 : Data := ⟨![[(0, 2), (4, 0), (5, 6), (7, 4), (8, 1)], [(2, 8), (3, 6), (5, 7), (6, 1), (8, 4)], [(1, 1), (3, 4), (4, 7), (7, 2), (8, 3)], [(0, 6), (2, 7), (3, 8), (4, 2), (6, 4)]], ![[[129], [160], [129, 260]], [[260], [160, 260]], [[258]], [[65], [20, 65]]]⟩
def k2 : Cache := ![(recBits% 11 0x34ae95528a2f4568a50da1942e84507a0cf11e0bc0642c814c29652aa5144a8732864cc919029c534a614a292520a394619832c648c81702dc5a0ae15a2ac5507c0f61e83c0670cc1902f05d0b40c01782e0440800f81e03a0700d81a02604808810),(recBits% 11 0xd2ba554a28bd16a1b43285d0aa1141a82bc4784f0192321640a614ba9652aa254428750ca14ca192322640a714c296528a494728c330658c81702dc5a8ae15a2ac3e07b0f41e0340660ca1782e85c0b40c41782d0420800f81d03806c0d0130240440800f),(recBits% 11 0xd2ba554a28bd16a2b4528650ba1141a82bc4784f05e0324644c854b295528a2543a8650a64cc899029c534a614b292520a394628a32c650c81702dc5b0b51682b8568ac1561f03d8780d019c3285e0ba16c1883005e0881082003a0700d81a03204808810),(recBits% 11 0xd2ca574a694518a2f45a8750ca1742a84d08a0ef0de13c1648c8d91321640a614ba96528a254428750c648c899029a530a594a290518660cb1923205c0b716c2d0570ad1562a83e0790f01a0330640bc1702d8310600b81082003c0740e01b02604808810)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x390b20d808430820940b80d01602301600a0d0921040a508a01322624c0848c614428448889110184288500941242402403005c0700c), 3)
def d3 : Data := ⟨![[(1, 4), (3, 5), (4, 8), (5, 7), (8, 0)], [(2, 6), (4, 0), (6, 8), (7, 4), (8, 2)], [(1, 6), (3, 8), (5, 0), (6, 4), (7, 1)], [(2, 0), (3, 4), (4, 1), (5, 5), (7, 7)]], ![[[18], [258], [40, 258]], [[260], [65, 260], [80, 260]], [[40], [160], [66, 160]], [[132], [9, 132], [24, 132]]]⟩
def k3 : Cache := ![(recBits% 11 0xd2ba554a28bd16a2b43685d07a0d415e23c3784f05e0324642c814c29752ca5144a8850ea1942994326640a714d29852ca414728c514660ca1902e05b0b51682b8560ab0f81ec3c0680ce1943205e0b60c41802f05a0881082003e0740e01a03204c09011),(recBits% 11 0xd2ba554a694516a2b43685d0aa1141e83505788f05e0324642c814c29652aa1d4328532864cc814d296528a494828a330658ca1922dc5b0b515c2b4560ab1541ec3d0780d019c3305e0ba1702d0310600bc1702d0440841001f03a0700d0130240440800f),(recBits% 11 0x34b295d2aa514628b515a2943a86d0ca1342283d06a0af09e0bc0646c814ba9652aa514428750ca14ca192322640a714c296524a314519832c5c0b716a2d0570ad1561f03d87a0f01a0338660ca1902f05d0b816c1802f05a0841001f03a0700d81902604808810),(recBits% 11 0x69652ba554a28c517a2d43a86d0ca1742a84507a0d415e1bc2782f0191321640a594aa8850ea1942994322640a714d29852ca514929051ca30cc1943205c0b616a2b8560ab1541f03d8780d019c3285d0b61681883005a0881081f03a0700d81a0260440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B0


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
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

def z4 : ℕ × Shade := ((recBits% 11 0x360611c1081502602c04600a0940a804548a108a06284504a0131260428838c618a248458610a6120120160280380680c), 4)
def d4 : Data := ⟨![[(1, 2), (3, 6), (6, 5), (7, 3), (8, 7)], [(0, 2), (1, 3), (2, 7), (5, 5), (6, 6)], [(0, 0), (3, 7), (4, 5), (5, 3), (7, 6)], [(2, 6), (4, 3), (6, 0), (7, 8), (8, 5)]], ![[[258], [192, 258]], [[3], [5], [5, 258]], [[40], [160], [5, 160]], [[20]]]⟩
def k4 : Cache := ![(recBits% 11 0x34ae95528a2f45a8ad14a1b43283d06a0af11e0bc0644c859029852ca5544a8750ca14c9991320538a694b292520a314519832c650c81702dc5b0b51682b8568ac1561f03d87a0d019c330650c81782e85c0b60c41802f05a0881082003e0740e01a03204808810),(recBits% 11 0x34b295d2aa534a28c517a2b45286d0ca1542684507786f09e0bc0648c859029852ea5544a8850ea18c9991320534a614a29051ca30cc194324640b816a2d0570ac1541f03d87a0f21a0338650c81782e85c0b40c41802f05c0881081e03a06809812),(recBits% 11 0x34b295d2aa514628bd16a2b45286d0ca1742a84d07a0cf0de13c1780c899029752ca554a28850ea18ca193320538a694c296528a494828e518660ca1702d85a8b415c2b0558aa0f81ec3c0680ce1943205e0ba16c2d0310600bc1102104007c0e81c03404c09011),(recBits% 11 0x695529a5145e8b515a1b43285d08a0f415e23c1780c9191321640a614b295512a1d4328532864cc814e29a52ca514928c514660cb1923205c0b716c2d4570ac1562a83e07b0f41e0340660bc1742e05a0620c01782e05a0881081f03806c0d0130240440800f)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x720d81b0108e0540980cc09412814528a108207284504991302124188290414024848890116188308600a61201281a02c0540700c), 6)
def d5 : Data := ⟨![[(0, 3), (1, 0), (2, 2), (4, 4), (5, 5)], [(1, 7), (5, 2), (6, 1), (7, 0), (8, 5)], [(0, 1), (3, 4), (4, 5), (6, 0), (8, 7)], [(3, 0), (4, 3), (5, 4), (6, 8), (7, 5)]], ![[[3], [6], [3, 20]], [[66], [66, 260]], [[24], [65], [257]], [[192], [24, 192]]]⟩
def k5 : Cache := ![(recBits% 11 0x1a594ae95529a514628bd14a1d4368650aa1341e833c4784f05e0323644c859029852ea554a289510a1d43194324644c814e29a528a494828e518658ca1923205b8b51682b4560aa0f81e83c8780d01943205e0b81681883005c0880f01d03806809011),(recBits% 11 0xd2ba554a694516a2b45286d0ca1742283d06a0af11e0bc0648c899029852aa5144a8750ca14ca193322640a714d292520a30cc1963205c0b716c2b8568ac0f81ec3d0790d019c330650c81782e85b0620c01782d0440841001f03a0700d81a03204808810),(recBits% 11 0x1a574aa94516a2b45286d0ca1742a84507788f09e0324646c8990b20530a5d4b295512a2143a86328644c814e29852ca514728c330658ca16e2d85a8b415c2b4560ab1541ec3c0680ce1943205e0ba16c1883005e0881082003c0740e01b03404c09010),(recBits% 11 0x1a594aa94d18a2f45a8ad0ea1b43285d0aa1342283505782f0191b21640a5d4b295528a1d43285328648c814e29852ca514928e518a28cc1963245c0b716a2d0570ab1541f03d87a0d01983205e0ba1702d0310600bc1702204207c0f01d03806c0d0190240440800f)]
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
def z6 : ℕ × Shade := ((recBits% 11 0xd82b0360210c2082504205c0680ac0980a825008a109a062845009910518828c49091112220308520a21402504904c0941201902a0500700c), 5)
def d6 : Data := ⟨![[(3, 0), (4, 4), (6, 3), (7, 2), (8, 1)], [(0, 0), (1, 4), (2, 1), (4, 8), (8, 2)], [(3, 6), (4, 3), (5, 4), (6, 1), (7, 7)], [(2, 0), (5, 2), (6, 8), (7, 3), (8, 4)]], ![[[24], [264], [129, 264]], [[6], [258], [5, 258]], [[192], [34, 192]], [[132]]]⟩
def k6 : Cache := ![(recBits% 11 0xd2ba5345e8b515a294368650ba1542283d06a0af11e0bc0648c8990b20530a594aa94512a1d42994326640a714d296524a314519832c650c91702dc5b0b51682b8568ab1541f03d0680ce1983205e0ba1702d0310600bc1702204007c0f01d0380680c8130240440800f),(recBits% 11 0x34ae95529a5145e8ad14a1942a84507a0cf11e1bc2782f0192323644c859029852aa5144a8850e650c9191320538a694c29051ca30cc194324640b816e2d45a0ae15a2b05507a0f21e0340650c81782e05a0620c01782e0420780e81c03404c09011),(recBits% 11 0x34b295d2aa3145e8b515a2943a86d0ca1742a84d08a0f419e13c1646c859029752ca554a28850ca14ca192320538a614b294524a394628a330658c91702dc5a8ae15a2a83e07b0f419c330640bc1742e03005e0b81102104007c0f01d03806c0c8130240440800f),(recBits% 11 0x1a554a694517a2d45686d0ba1542283d06a0af11e0bc0648c899029852aa1d4328532864cc899029c534a5949290514660cb1902e05b8b615c2b05507c0f61e83c0680ce1983285e0ba1702d85a0620c01782e05a0881082003a06c0d0130240440800f)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x1c85906c042381502604406808a0914a12422841039422804c88590518a310510a11402484808a112180288190300580a80e), 8)
def d7 : Data := ⟨![[(4, 4), (5, 2), (6, 6), (7, 5), (8, 3)], [(3, 3), (4, 7), (5, 0), (7, 1), (8, 2)], [(0, 7), (2, 1), (3, 5), (6, 3), (8, 4)], [(0, 1), (1, 5), (3, 6), (6, 7), (7, 3)]], ![[[80], [160]], [[24], [40], [24, 260]], [[257], [6, 257]], []]⟩
def k7 : Cache := ![(recBits% 11 0x34ae95529a5145e8b515a294368650ba1541e83505788f05e0324644a614b295528a2543a8650a650c894e29a52ca5149290514660cb1943205c0b61682b8568aa0f81ec3d0790d019c3305e0ba1702d8310600bc1702d0420800f81e03a0700d01902604808810),(recBits% 11 0x695d2aa5345e8ad14a1b43285508a0f41a82bc4782f0192321640a614b294512a1d4328532864cc919029c534a614b294520a394628a330658b816e2d45a0ae15a2ac5507c0f419c330640bc1742d0310600b81102104007c0e81c0360680c8130240440800f),(recBits% 11 0x34ae94d28a2f45a8a50da1942e84506788f09e0bc0646c8990b20530a5d4b289510a1d43194322640a714c296528a494728c330658c91702dc5a0ae15a2b0558aa0f81ec3c0680ce1983205e0ba1702d85a0620c0170220400780e81c03604808810),(recBits% 11 0x34b295d29a514628bd16a2b4528750ca1542684507784f05e0323644c859029652aa514428750c650c919029c530a514928e518660c91902e05b8b61682b8568aa0f81ec3c8680ce198328640bc1742e05a0620c0170210400780e81c03404c09011)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B4


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B8
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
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

def z8 : ℕ × Shade := ((recBits% 11 0x390b204228430820940a813016023015068a909211420819029422824cc8490820c414820c414228049091114220308510a0128248480300580a00d), 3)
def d8 : Data := ⟨![[(1, 8), (2, 2), (3, 1), (4, 4), (7, 0)], [(3, 5), (4, 0), (5, 2), (6, 4), (8, 1)], [(0, 4), (5, 7), (6, 5), (7, 1), (8, 2)], [(0, 8), (2, 0), (3, 6), (5, 4), (6, 1)]], ![[[6], [24], [24, 160]], [[24], [24, 260]], [[65], [192]], [[9], [36], [36, 65]]]⟩
def k8 : Cache := ![(recBits% 11 0x69652ba534a28c516a2943a86d0ca1742684507a0d415e1bc2780c8d9132152ea594a28850ea1942994324644c814e29a530a594929051ca314519832c648c81702dc5b0b415c2b4560ab0f81e0340660c81782e05b0600b8168220420740e01b03204c09011),(recBits% 11 0xd2ba554a68b515a294368650ba1542283d06a0af11e0bc0648c8d90b20530a5d4b295528a254428750ca14ca192320538a614b294524a394628a330658c91702dc5a8b415c2b45587c0f61a0338660c81782e85c0b40c41802f0420800f81e03a0700d81a0260480800f),(recBits% 11 0x1a574aa94517a2d45686d0ca1742a84507a0cf05e0324644c814c296528a2543a8632864cc899029c534a594a292520660cb1943205c0b716c2d0570ad1541ec3d0790f01a0338660ca1902f05d0b81681883005e0b81102003e0780e81c03404808810),(recBits% 11 0xd2ca574a694518a2d4528750da1742a84d08a0f419e1bc2782f0192322642a614ba96528a2544286326644c814d29852ca514828e518660c91902e05a0ae1582ac5507c0f61e43c0680ce1983205e0ba1702d85a0620c01082003c0740e01b02604808810)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x3902c1c2284304605408604c058028145484d0320528450098930214424830c618a310510a0112220290510920940d0190300580a00c), 2)
def d9 : Data := ⟨![[(0, 3), (2, 1), (3, 7), (4, 8), (5, 4)], [(1, 8), (5, 1), (6, 0), (7, 5), (8, 4)], [(0, 8), (3, 1), (4, 4), (5, 6), (7, 0)], [(1, 0), (2, 4), (3, 8), (4, 3), (6, 1)]], ![[], [[258], [36, 258]], [[24], [129], [24, 129]], [[24], [24, 65]]]⟩
def k9 : Cache := ![(recBits% 11 0x34b295d29a514628bd16a2943a86d0ca1742a84d08a0f419e23c3782f0191b22642c814c296528a254428750c650c9191320538a694c296528a414728c32c648c816e2d85a0ad1582ac3e0790f01a0330640bc1702d85a0620c0170220420780e81c03604c09011),(recBits% 11 0xd2ba554a694517a2d4568a50ca1742283505788f05e0324644c814c29652aa2543a8650a650c899029c534a594828c514660ca1902e05b8b415c2b45607c0f61e43c0680ce198328640bc1742e05b0620c01782e05a0881082003e0740d81a03204c09011),(recBits% 11 0xd2ca554a28c517a2d4568a50ea1b43285d0aa1141e833c3784f05e0322642c814ba9652aa1d43194326644c814e29852ca5149290518660ca1902d85a8b415c2b0558aa0f61e0340650c81782e85b0b40c41802f0440841001f03c0740e01b03404c09011),(recBits% 11 0x69652ba534a28c517a2d4528750da1942e84d08a0f419e1bc2782f0192323644c859029852ea5144a8850ea1942992322640a694c296520a394519832c648c81702dc5b0ae1582ac3e0790d01983205e0b816c1883005c0b4110210400740e01b03204808810)]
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
def z10 : ℕ × Shade := ((recBits% 11 0x720e40b05606c04228430460230345484908a0640a810a1140214424828c61402484808911018c290510a01241282403005c0700c), 6)
def d10 : Data := ⟨![[(2, 3), (3, 7), (5, 8), (6, 4), (8, 5)], [(1, 7), (3, 5), (6, 1), (7, 2), (8, 8)], [(0, 0), (1, 8), (3, 2), (7, 5), (8, 4)], [(2, 4), (4, 0), (5, 2), (6, 3), (7, 1)]], ![[[36]], [[192], [3, 192]], [[3], [258], [3, 260]], [[160]]]⟩
def k10 : Cache := ![(recBits% 11 0xd2ba554a28bd16a2b4368650ba1542283d06a0af11e0bc0648c8d90b20530a5d4b295512a2143a85324644c814e29852ca514928e518a28cc1963205b8b515c2b45587c0f61e0340670cc1782e85c0b61681883005e0881082003e0740e01a0240440800f),(recBits% 11 0xd2ba554a28b515a294368650ba1141a82bc1780c9191321640a614b295528a2543a8632864cc814e29a52ca494628a330658c81702dc5b0b415c2b4560ab0f61e83c0680ce1983285e0b816c1883005e0b41102103e0700d81a03204c09011),(recBits% 11 0x695d29a5145e8ad14a1b43284507a0cf11e13c0648c8990a9852ca554a28950ea18ca192322640a714d298528a494828c330658c91902e05b0b51682b8568ac1541f03d8780d019c330650c81782e85a0620c0170220420800f01d03806c09811),(recBits% 11 0xd2ca574aa94d28a3145e8ad0ea1b43285508a0f41a82bc2782f0191b2052ea594aa8850ea1942994324640a714c296528a494628a32c648c81702dc5a8ae1562a83e07b0f41e0340670cc1782e85a0620bc1702d0420800f81d03806c0d0130240440800f)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x720e40b05606c042284304a0840880ac0980281424845021432624288310518c310518891101882804a0920941201a0320600b00f), 3)
def d11 : Data := ⟨![[(0, 7), (1, 2), (3, 5), (4, 0), (5, 6)], [(2, 8), (3, 1), (5, 4), (7, 7), (8, 0)], [(0, 0), (1, 5), (4, 7), (7, 4), (8, 8)], [(3, 7), (4, 2), (5, 1), (6, 0), (7, 8)]], ![[[18]], [[36], [40], [36, 129]], [[3], [3, 24]], [[40], [80], [160]]]⟩
def k11 : Cache := ![(recBits% 11 0x34ae94d28a3145e8ad14a1d4368650aa1342283bc4786f05e0323644c814ba9652aa5144a8850ea18ca192322640a714d298528a414728c32c648c816c2d45a0ad1582a83e0790f01a0330650c81702d0310600b8110210400740e01b03404c09011),(recBits% 11 0x1a574aa94517a2d45686d0ca1542283d06a0af11e13c1780c9190b20530a594aa8950ea14ca193324644a714d296528a494828e518a28cc1962dc5a8ae15a2ac5507c0f61e0340670cc1782e85c0b61681883005e0b41102003e0740e01a02604808810),(recBits% 11 0x34ae95529a5145e8b514a1b43285508a0f419e23c2780c9191321640a614b295528a2543a86326644c814e298528a494828e518658ca1923205c0b716c2d4570ad1582a83e0790f01a0338650c81782e85a0620c01782e0440840f01d03606809011),(recBits% 11 0x34b295d2aa534628bd16a2b4528750da1742a84d08a0f415e13c1780c8d9029752ca554a28850ca14c919029c530a594a29251ca31451963245c0b51682b8568ab1541f03d87a0d019c3205e0ba1702d0310600bc170220420800f81d03806c0d0190240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B8


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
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

def z12 : ℕ × Shade := ((recBits% 11 0x390a1041182102a04c0880ac0141281456815021412804c89890920c410638a1140244450620c01482885004c0941201a0300500700d), 3)
def d12 : Data := ⟨![[(0, 4), (3, 0), (4, 6), (6, 7), (8, 8)], [(2, 4), (3, 2), (5, 7), (6, 8), (8, 5)], [(1, 1), (2, 8), (4, 2), (7, 5), (8, 6)], [(0, 0), (3, 4), (4, 1), (5, 5), (7, 7)]], ![[[9]], [[36], [36, 65]], [[6], [6, 257]], [[9], [24], [24, 132]]]⟩
def k12 : Cache := ![(recBits% 11 0x34ae95528a2f45a8ad14a1942e85508a0f419e23c2782f0192323642c814c29752ca5144a8850ea18ca191320538a614b294524a394619832c650c81702dc5b0b51682b8568ac1561f03d8780d01943205e0ba1681882f0440841001f03c0740e01b03404c09010),(recBits% 11 0xd2ba554a28bd16a2b43685d0aa1141e82bc4784f05e0324646c859029852ea594aa89510a1d43285328648c899029c530a514728c514660cb1902e05b8ae15a2ac3d87a0f01a0338650bc1742e05b0b40c41802d0420800f81d03806c0d0130240440800f),(recBits% 11 0x695d2aa5345e8b514a1b43285d08a0d415e23c2782c8990b20530a594a28950ea1942994326644c814e29a52ca494728c514660cb194324640b816e2d0570ad1582ac3e0790f01a0338640bc1742d8310600bc1702d0440800e81c03604808810),(recBits% 11 0x34b295d28a3145e8b515a294368650ba1542684507a0cf0de0bc0644c859029752ca554428750c650c9991320538a694c296528a494728c330650c81702d85a8b415c2b05507c0f019c328640bc1742d83005e0881001f03c0740e01a02604808810)]
theorem table12 : correct roots z12.1 d12 k12 = true := by decide +kernel
theorem single12 : fast roots z12.1 z12.2 d12 k12 1 = true := by decide +kernel
def q12 := quick z12.1 z12.2 d12 k12 2
theorem step12_0 : (pairRows.take 40).all q12 = true := by decide +kernel
theorem step12_1 : ((pairRows.drop 40).take 40).all q12 = true := by decide +kernel
theorem step12_2 : ((pairRows.drop 40).drop 40).all q12 = true := by decide +kernel
theorem double12 : fast roots z12.1 z12.2 d12 k12 2 = true := by
  change pairRows.all q12 = true
  apply joinRows 40 step12_0
  apply joinRows 40 step12_1
  exact step12_2

theorem tray12 : OddFour.Cells.check roots z12.1 z12.2 d12 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table12 single12 double12
theorem pass12 : certifyFull roots z12.1 z12.2 d12 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray12,by decide +kernel⟩
theorem ready12 : readyFull (base roots) (OddTwo.Small.colour z12.1) z12.2 := wordFull lab tri pass12
def z13 : ℕ × Shade := ((recBits% 11 0x1c859072058084704a08c0980b01141281454845082052824c89810a212420830c7142280488500941241302504806c0700c), 7)
def d13 : Data := ⟨![[(0, 1), (1, 3), (4, 4), (7, 8), (8, 5)], [(1, 1), (2, 4), (3, 2), (6, 3), (7, 5)], [(0, 6), (4, 3), (5, 5), (7, 1), (8, 4)], [(3, 6), (4, 5), (5, 4), (6, 8), (8, 0)]], ![[[3], [257]], [[132], [132, 258]], [[160], [257], [160, 257]], [[24], [264], [24, 65]]]⟩
def k13 : Cache := ![(recBits% 11 0xd2aa534a28bd16a2b45286d0ca1542283bc4784f05e0324644c859029852ca5144a8750c650c9991320538a694c294524a414619832c650c81702dc5b0b51682b8568ac1541f03d8790f01a0338650bc1742d0310600bc170220400780e81c03606809011),(recBits% 11 0x34b295d29a514628bd16a2943a86d0ba1341e83505784f05e0323644c8590296528a2143285328644c814e29852ca494728a330648c81702dc5a0ae15a2b05587c0f61e43c0680ce1982f05d0b816c1883005c0b4110210400740e01b03204808810),(recBits% 11 0x695d2aa534a28bd16a2b4368650ba1542283bc4784f05e0324642a614b294512a1d43194326648c814e29a530a594a29051ca30cc1963205c0b716a2d0570ad1562a83e07b0f41e0340660c81782e85c0620c01782e0440841001f03c0740e01b03404c09010),(recBits% 11 0x695529a2f45a8ad0da1942e85508a0f41a82bc2782f0192323642a614ba9652aa5144a8850ea1942994324640a714c296528a494628a330658c91702dc5a8b415a2ac5507b0f41a0338660c81782e85c0620c01782e0440800f81e03806c0d0190260480880f)]
theorem table13 : correct roots z13.1 d13 k13 = true := by decide +kernel
theorem single13 : fast roots z13.1 z13.2 d13 k13 1 = true := by decide +kernel
def q13 := quick z13.1 z13.2 d13 k13 2
theorem step13_0 : (pairRows.take 40).all q13 = true := by decide +kernel
theorem step13_1 : ((pairRows.drop 40).take 40).all q13 = true := by decide +kernel
theorem step13_2 : ((pairRows.drop 40).drop 40).all q13 = true := by decide +kernel
theorem double13 : fast roots z13.1 z13.2 d13 k13 2 = true := by
  change pairRows.all q13 = true
  apply joinRows 40 step13_0
  apply joinRows 40 step13_1
  exact step13_2

theorem tray13 : OddFour.Cells.check roots z13.1 z13.2 d13 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table13 single13 double13
theorem pass13 : certifyFull roots z13.1 z13.2 d13 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray13,by decide +kernel⟩
theorem ready13 : readyFull (base roots) (OddTwo.Small.colour z13.1) z13.2 := wordFull lab tri pass13
def z14 : ℕ × Shade := ((recBits% 11 0xe42c816061142182502a04c08808c094021340a810a19322624c08490818c31451091120228440610c0140248270340640a80e), 3)
def d14 : Data := ⟨![[(1, 8), (4, 7), (5, 0), (6, 5), (7, 6)], [(1, 1), (3, 5), (5, 8), (7, 2), (8, 0)], [(0, 5), (2, 0), (4, 4), (7, 7), (8, 8)], [(0, 7), (2, 5), (3, 1), (4, 0), (6, 6)]], ![[[34], [80], [80, 160]], [[34], [160], [160, 264]], [[132], [260], [3, 132]], [[20], [65], [20, 65]]]⟩
def k14 : Cache := ![(recBits% 11 0x34ae95529a514628bd16a2b4528750da1942684507a0d415e13c1780c8d90b2052ea594aa8850ea1942994324538a614b292518a28cc196324640b816e2d45a0ae1561f03d87a0f01a0338660c81782e85c0620c01782e0420800f81d03806c0d01902604808810),(recBits% 11 0xd2ba554a28bd16a2b45286d0ca1742283d06788f09e0bc0648c854c295528a2543a8650a650c9991320538a694c296520a394628a330658c81702dc5a8b415c2b43e07b0f41e0340670cc1942f05c0b60c41802d0440841001f03a06c0d01902604808810),(recBits% 11 0x34ae95529a5145e8a50ca1742a84507a0cf11e0bc0648c8990b2052ca5144a8750c64cc899029c534a614b294524a414719832c648c81702dc5b0b415c2b4560ab0f81ec3c8780d019c3205e0ba16c2d03005e0b8110210400780e81c03604c09010),(recBits% 11 0xd2ba534a28c517a2d4528750da1942e84d08a0cf0de13c1780c9191b21640a614ba96528a254428750c648c899029a530a594a28e518660cb1923205c0b716c2d0570ad1582a83e0790f01a03205e0b816c2d0310600b81082003c0740e01b02604808810)]
theorem table14 : correct roots z14.1 d14 k14 = true := by decide +kernel
theorem single14 : fast roots z14.1 z14.2 d14 k14 1 = true := by decide +kernel
def q14 := quick z14.1 z14.2 d14 k14 2
theorem step14_0 : (pairRows.take 40).all q14 = true := by decide +kernel
theorem step14_1 : ((pairRows.drop 40).take 40).all q14 = true := by decide +kernel
theorem step14_2 : ((pairRows.drop 40).drop 40).all q14 = true := by decide +kernel
theorem double14 : fast roots z14.1 z14.2 d14 k14 2 = true := by
  change pairRows.all q14 = true
  apply joinRows 40 step14_0
  apply joinRows 40 step14_1
  exact step14_2

theorem tray14 : OddFour.Cells.check roots z14.1 z14.2 d14 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table14 single14 double14
theorem pass14 : certifyFull roots z14.1 z14.2 d14 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray14,by decide +kernel⟩
theorem ready14 : readyFull (base roots) (OddTwo.Small.colour z14.1) z14.2 := wordFull lab tri pass14
def z15 : ℕ × Shade := ((recBits% 11 0x1c83606c042284304205406808c098022a4528a108a1040e5009990a212418630c5188288488880c4180290510480680c00d), 6)
def d15 : Data := ⟨![[(1, 3), (2, 7), (5, 8), (6, 0), (7, 4)], [(3, 3), (4, 8), (6, 7), (7, 1), (8, 0)], [(0, 3), (1, 8), (3, 2), (4, 4), (8, 7)], [(2, 4), (3, 0), (5, 5), (6, 2), (8, 8)]], ![[[132], [160], [6, 160]], [[80]], [[3], [258], [9, 258]], [[36], [40]]]⟩
def k15 : Cache := ![(recBits% 11 0xd2ca574aa94d28a3145e8b514a1b43285d09a1141e83505784f05e0321640a5d4b28850ca14ca192322640a714c29651ca3145196324640b816e2d0570ad1561f03d87a0f21e0340670cc1902f05c0b60c41802f05c0b4110210400740d81902604808810),(recBits% 11 0x1a574aa94d16a2b45286d0ca1742a84507a0d415e23c1780c8990b20530a594aa8950ea14ca19029c534a594a292520a314519832c650c91702dc5b0b51682b8560ab1541f03d87a0d019c330640ba1702d03105e0b81102104007c0f01c0360680c8130240440800f),(recBits% 11 0x695d29a5145e8b515a2943285508a0f419e23c3784f05e0324646c8990b20530a5d4b295512a2143994324644c814e29a530a514928e518660c91902e05b8b51682b8568ac1541f03c8780d0198328640bc1702d0310600b8110210400780e81c03606809812),(recBits% 11 0x695d2aa5145e8b515a1b43285d08a0d415e23c1780c9191b20530a5d4b295510a1d43285328648c899029c530a594a29251ca30cc1962e05a8ae15a2ac5507c0f61e0340670cc1942f05d0b81681883005e0b41102103e0740e01b0260440800f)]
theorem table15 : correct roots z15.1 d15 k15 = true := by decide +kernel
theorem single15 : fast roots z15.1 z15.2 d15 k15 1 = true := by decide +kernel
def q15 := quick z15.1 z15.2 d15 k15 2
theorem step15_0 : (pairRows.take 40).all q15 = true := by decide +kernel
theorem step15_1 : ((pairRows.drop 40).take 40).all q15 = true := by decide +kernel
theorem step15_2 : ((pairRows.drop 40).drop 40).all q15 = true := by decide +kernel
theorem double15 : fast roots z15.1 z15.2 d15 k15 2 = true := by
  change pairRows.all q15 = true
  apply joinRows 40 step15_0
  apply joinRows 40 step15_1
  exact step15_2

theorem tray15 : OddFour.Cells.check roots z15.1 z15.2 d15 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table15 single15 double15
theorem pass15 : certifyFull roots z15.1 z15.2 d15 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray15,by decide +kernel⟩
theorem ready15 : readyFull (base roots) (OddTwo.Small.colour z15.1) z15.2 := wordFull lab tri pass15
def batch : Palette := [z12, z13, z14, z15]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready12
  · exact ready13
  · exact ready14
  · exact ready15
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B12
