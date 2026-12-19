module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y4.B0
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

def z0 : ℕ × Shade := ((recBits% 11 0xe08a0b41261c12822e09c024148088910a1340a508a0940246448848a21202284488810c214388440520a0130250480680c00e), 3)
def d0 : Data := ⟨![[(1, 6), (3, 1), (4, 5), (7, 7), (8, 2)], [(1, 8), (4, 6), (5, 2), (7, 0), (8, 4)], [(0, 5), (5, 0), (6, 6), (7, 4), (8, 7)], [(0, 8), (2, 7), (4, 4), (6, 0), (8, 5)]], ![[[136]], [[18], [18, 40]], [[33]], [[5], [68], [80]]]⟩
def k0 : Cache := ![(recBits% 11 0x1a574aa94517a2d4556a2d15a0ab15529852ca554a28750ca14ca1913205b0b596a2d0560ab9562aa550a694c296330658ca1902e05b8b61682b8560ab1522a0538a60bc1742d8590b01541b0350680c41782d0440840f81d03806c0d01902604808810),(recBits% 11 0x1a554a694517a2d4516a2d25a0ab1552a8530a594aa8950ca14ca193324640b616b2d45a4ab9562aa550a714d29632c648c81702dc5a8b415c2b4558a91502942f05c0b21602b85506c0d41a0330620c01782e05a0881082003e0740d81a03204808810),(recBits% 11 0x1a574aa94517a2b4516a2d25a2b41562a9550a614b295528a2543a86326644c816c2d65a4b41582aa550a714d296528660ca1902e05b8b61682b4560aa1522a02f05d0b81682c8580ae1581b0350680cc1903005e0b81102104007c0e81c03604c08810),(recBits% 11 0x34aa94d28a2f45a8a2d45a6b45682ac556aa954aa8530a5d4b289510a1d431943205b0b51692b0550a714c296528660cb1923205c0b716c2d0570ad1582a8548a814e2982f05b0b41642c05606c0d41a0330640c41802f0420800f01d03604c09010)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x1a0f30a6042284308209411704e05c0242482885082064085049112021028450093114224430720921202202b04c0940d0190300540a00d), 6)
def d1 : Data := ⟨![[(0, 0), (2, 2), (3, 1), (4, 8), (8, 4)], [(0, 7), (2, 5), (4, 0), (7, 4), (8, 1)], [(1, 5), (4, 7), (5, 0), (6, 4), (7, 3)], [(1, 4), (5, 1), (6, 3), (7, 8), (8, 2)]], ![[[17]], [[17], [129], [132]], [[18], [18, 33], [18, 68]], [[66], [66, 136]]]⟩
def k1 : Cache := ![(recBits% 11 0x34ae94d28a2f45a8a2d45a4b45682ac556aa14c297528a254428750c650c91902d85acb49682b055cab14e29a52ca50cc196324640b816c2d0570ad1582ac550a814e2982f05c0b61682c85606c0cc190310600b8110210400780e81c03604c09011),(recBits% 11 0x695d2aa5345e8b5145a8b45682ac554aa554296528a2543994326644c816c2d65a8b41582ae550a694c296528660cb194324640b816e2d85a0ae15a2b0558aa15229c5305e0ba16c2d0580ac0d81a8340660c81883005e0b8110210400740e01b02604808810),(recBits% 11 0x69652ba554a28c517a2d4568a2d35a4b4155aaa552aa14ba9652aa514428750c650c91902d85a8b49582aa550a714c29632c648c81702dc5a8b415c2b4558a914c2942e85c0b21602b85506c0d41a0330620c01782e05a0881082003806c0d01902604808810),(recBits% 11 0xd2ba554a694517a2d4568a2d45a4b45682aa552aa14c296528a2543a8650a64cc89902d85acb49682b055caa95429c534660cb1902e05b0b415c2b4560a915029c2f05d0b61642c0570aa0d81a0330620c01782e05a0881082003e0740e01a03204808810)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x705609c114161041370490d08205408508a01232244448810921028850092122220438710e01282484608a1101482604a0680c00e), 0)
def d2 : Data := ⟨![[(0, 5), (3, 4), (6, 6), (7, 2), (8, 3)], [(3, 7), (4, 1), (5, 2), (7, 5), (8, 6)], [(4, 4), (5, 7), (6, 1), (7, 6), (8, 5)], [(0, 1), (1, 8), (2, 4), (4, 2), (5, 3)]], ![[[9], [129], [72, 129]], [[40], [264], [18, 40]], [[80], [36, 80]], [[3], [33], [34]]]⟩
def k2 : Cache := ![(recBits% 11 0xd2ba554a28bd16a2b4516a2d25a2b41562aa550a614b295528a1d43194326644b616b2d0560ab9552a8534a594a19832c650b816e2d45a0ae15a2b0558aa1522a0538a60bc1742d85a0b21602b85606c0d0190310600881082003e0740e01b03404c09011),(recBits% 11 0xd2ba5545e8b515a28b51692d0558aa954a9852ca5144a8750ca14ca1923205b0b596a2d2560ab9562aa538a694c296528660c916e2d45a0ae15a2a8548a814c2942e85c0b41642c05706c0d41983005e0b81102003e0780e81c0360680c8130240440800f),(recBits% 11 0x34ae94d28a2f45a8ad145a8b4968aac554aa55429852aa5144a8750ca14c99912d85acb49682b055caa14e29a52ca50cb1943205c0b61682b8568aa1522a0538a50bc1702d8590b015c1b0350680cc1903105e0b81682104007c0f01d03806c0d01902604808810),(recBits% 11 0x1a594ae95529a3145e8a2d45a4b41562ab554aa55429852ea554428750c650c91913205b0b596a2d0560ab9552a8534a614a196328648c816e2d45a0ad1582a05385e0b81682c8570ac0d81a0320620c01782e0440840f01d03806809812)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x1c158270450684308208b8270290910a0728450091121240444881081462484808910a2103804a0921141502604806c0b015), 4)
def d3 : Data := ⟨![[(0, 7), (4, 3), (6, 0), (7, 1), (8, 5)], [(3, 0), (5, 7), (6, 2), (7, 5), (8, 1)], [(0, 1), (1, 5), (3, 6), (4, 7), (8, 8)], [(2, 7), (4, 8), (5, 1), (7, 3), (8, 6)]], ![[[80], [80, 129]], [[72], [136]], [[9], [18], [18, 129]], []]⟩
def k3 : Cache := ![(recBits% 11 0x34ae95528a2f45a8ad145a8b49682ac554aa55429852aa5144a8750c64cc816c2d65a4ac1572a8538a594a19832c650c91902dc5b0b51682b8568ac1562a8548a814e1782e85c0b41642c05706c0d41a0330640c01782e0440841001f03c0740e01b03404c09010),(recBits% 11 0x695d2aa5345e8ad145a8b4968ad0558aa54c29652aa2543a8650a650c89902d85acac1572aa550a694b294330658ca1702d85a0ae15a2a8548a814e2942f05d0b816c2d0590b01582a83606a0d01983105e0b81102104007c0f01d03806c0d01902604808810),(recBits% 11 0x34ae94d28a2f45a8ad145a8b4968ad0558aad54aa8530a5d4b295528a2143a86328648c816c2d25a0ac1572ac554aa14e29a530658c91902e05b8b61682b8568ac1542a4540a714c1782d0590ae1581b0350640c4180210400780e81c03404c09011),(recBits% 11 0x34aa94d28a2f45a8aad45a4b41562aa552aa14c29652aa2543a8532864cc91902d85acb51692b0558aa94e29a52ca50cc1963205c0b716a2b8568ab1542a4530a50ba1702d0590b015c2a83606a0d0198320620c01782e05a0881082003806c0d0130240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y4.B0
