module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6.B0
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [131, 304, 328, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z0 : ℕ × Shade := ((recBits% 11 0xe11c214826140a81101a02b02602a0940243444885101812244408510921041c5189212224044888108184300520a2124230450880c81502904c0900d815), 5)
def d0_0 : Data := ⟨![[(4, 1), (1, 4), (8, 0), (0, 3), (3, 2)], [(8, 2), (6, 3), (5, 0), (7, 4), (1, 1)], [(2, 1), (7, 2), (8, 7), (6, 4), (3, 0)], [(8, 8), (5, 6), (7, 1), (2, 0), (0, 4)]], ![[[18], [24], [18, 257]], [[34], [96]], [[12], [136]], [[33], [257], [6, 33]]]⟩
def k0_0 : Cache := ![(recBits% 11 0x68750da1542683505788f0de13c1780c9191b22642c816a2d35a4b4555aaa552aa0f19e23c2780ca193322560ab9562aa550a714d298528a494728c514658ca1923205c0b716c2d45a0ae1582a8548a714c1e83c8680ce1983285d0b81642b85607e0f81e0350680c81782e05a0881082003c06c0d019),(recBits% 11 0x1a1b43285d09a1141e833c4784f0192321640b51692d15a0ab1552a9550790f1994326640ac1572ac550a694c294524a414728a330658c91902e05b8b51682b4550a814c2943e07b0f41e0340670cc1943205d0b816c2c8580ae1582a84007c0f41e0350680cc190310600bc1702d0420800f81e03a0700d81a),(recBits% 11 0x68750da1742a84d08a0d415e23c2780c9191b22640b5169ad25a0aad541e43c4780c9191320560ab15529c52ca514928e518a28cb194324640b816e2d4570ad1582ac550a915029c5307b0f41e43c0680ce1983285e0ba1702d0590b01582a83e07a0d41a0330640c01782e05a0881082003e0740e01b),(recBits% 11 0xd0ea1b43285d08a0ef11e1bc0648c8d902d45a6b45562ab552aa0f21e33c4780ca192322640ac1562aa550a714d29852ca514828e518660cb1942e05b0b415c2b4560aa1502943e07b0f41e43c0680cc1902f05d0b816c2d0580ae1582a83e07a0f01b0350680c81802f05c0b41102003e06c0d019)]
theorem table0_0 : correct roots z0.1 d0_0 k0_0 = true := by decide +kernel
theorem single0_0 : fast roots z0.1 z0.2 d0_0 k0_0 1 = true := by decide +kernel
def q0_0 := quick z0.1 z0.2 d0_0 k0_0 2
theorem step0_0_0 : (pairRows.take 40).all q0_0 = true := by decide +kernel
theorem step0_0_1 : ((pairRows.drop 40).take 40).all q0_0 = true := by decide +kernel
theorem step0_0_2 : (((pairRows.drop 40).drop 40).take 40).all q0_0 = true := by decide +kernel
theorem step0_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q0_0 = true := by decide +kernel
theorem double0_0 : fast roots z0.1 z0.2 d0_0 k0_0 2 = true := by
  change pairRows.all q0_0 = true
  apply joinRows 40 step0_0_0
  apply joinRows 40 step0_0_1
  apply joinRows 40 step0_0_2
  exact step0_0_3
theorem checked0_0 : check roots z0.1 z0.2 d0_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table0_0 single0_0 double0_0
theorem pass0 : certify roots z0.1 z0.2 d0_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked0_0,Bool.and_self]
  · decide +kernel
theorem ready0 : ready (base roots) (OddTwo.Small.colour z0.1) z0.2 := word lab tri pass0
def z1 : ℕ × Shade := ((recBits% 11 0xe12a4348205409811015412814849052022141c830c114228044c8510920c414820a01242444808910e188308510921202202b04c0600b015), 2)
def d1_0 : Data := ⟨![[(6, 1), (5, 3), (0, 0), (8, 5), (3, 7)], [(8, 8), (7, 3), (4, 4), (1, 0), (5, 5)], [(1, 4), (8, 1), (7, 8), (0, 3), (2, 5)], [(3, 5), (7, 1), (2, 3), (8, 6), (4, 8)]], ![[[40], [65]], [[18], [18, 33]], [[6], [6, 33]], [[24], [6, 24]]]⟩
def k1_0 : Cache := ![(recBits% 11 0x343285d0aa1341a82bc4786f0592323644c8169ad25a2b4155aaa552aa0f21e33c4650c91912b055cab15529c534a614b290518658ca16e2d85a0ae15a2b0550a91502943d87a0f21e0340670cc1943205e0ba1702d0590b01581f83d0780d41a0330640c01702d0440841001f03a0700d019),(recBits% 11 0x343a8650ba1342283d06788f09e0323644c816a2d35a0ab155aaa55078cf09e0326644c81582ae558aa94e29852ca514929051ca3145196328648c816e2d85a8b41582ac550a814e2983e07b0f21e0340670ca1902f05a0b21602b0550800f81e83c06c0d0198310600b81682204007c0f01d03806c0d019),(recBits% 11 0x68750da1942683d05788f0de0bc0648c8d90b205a8b4d68ad0558aad54aa83c878cf11e1326648c89902ae554aa14e29a530a594928e518a28cc196328640b716c2d45a0ae15a2b0558a914c2943e07b0f41e43c0670cc1943205e0b816c2c8570aa0fc1f03d0780d81a8330620bc1702104006c0d019),(recBits% 11 0x1a1d43285d0aa1341e83505788f0de13c0648c89902d35a4b41562ab554790f19e23c2780c999232255caa95429c530a594a292520a394628a330658ca1702dc5a8b415c2b4560ab1542a0538a614a1e83c8670ca1902e85b0b41602b8550800fc1e8350680cc1883005e0b81102103c0740d019)]
theorem table1_0 : correct roots z1.1 d1_0 k1_0 = true := by decide +kernel
theorem single1_0 : fast roots z1.1 z1.2 d1_0 k1_0 1 = true := by decide +kernel
def q1_0 := quick z1.1 z1.2 d1_0 k1_0 2
theorem step1_0_0 : (pairRows.take 40).all q1_0 = true := by decide +kernel
theorem step1_0_1 : ((pairRows.drop 40).take 40).all q1_0 = true := by decide +kernel
theorem step1_0_2 : (((pairRows.drop 40).drop 40).take 40).all q1_0 = true := by decide +kernel
theorem step1_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q1_0 = true := by decide +kernel
theorem double1_0 : fast roots z1.1 z1.2 d1_0 k1_0 2 = true := by
  change pairRows.all q1_0 = true
  apply joinRows 40 step1_0_0
  apply joinRows 40 step1_0_1
  apply joinRows 40 step1_0_2
  exact step1_0_3
theorem checked1_0 : check roots z1.1 z1.2 d1_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table1_0 single1_0 double1_0
theorem pass1 : certify roots z1.1 z1.2 d1_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked1_0,Bool.and_self]
  · decide +kernel
theorem ready1 : ready (base roots) (OddTwo.Small.colour z1.1) z1.2 := word lab tri pass1
def z2 : ℕ × Shade := ((recBits% 11 0x384e90cc198102a03405604c0540a4248290110a20418608a01122204288490820a410510a111422043085108188290510960c81883004c0900c816), 4)
def d2_0 : Data := ⟨![[(3, 1), (4, 2), (5, 8), (2, 3), (8, 0)], [(1, 6), (6, 0), (8, 1), (0, 8), (7, 5)], [(3, 8), (0, 2), (8, 5), (1, 3), (2, 1)], [(8, 7), (5, 1), (6, 8), (4, 5), (7, 0)]], ![[[36], [36, 80]], [[192], [257], [68, 257]], [[6], [9], [6, 9]], [[80], [144]]]⟩
def k2_0 : Cache := ![(recBits% 11 0xd0da1942e85508a0f41a82bc4786f09e0bc0648c8d902d45a6b49682ac554aa4f21e33c2780ca193324560ab1552a8538a694c296528a494728c514660cb1922d45a0ae15a2ac550a91502985287c0f61e8340660c81782e85a0b015c2a84007c0f41a8340660c41802f05c0881001e03a06c0d019),(recBits% 11 0x1a1d43685d09a0cf0de1323644c85902d35a4b45682ab554aa5541e43c6788f0194326640ab9562a8538a694c29251ca28cc196328648b816e2d85a0ad1582ac548a714c2943e07b0f41e43c0680ce1983285e0b816c2c8570aa1001f83e07a0f01b0350680bc1702d0440841001f03a06c0d019),(recBits% 11 0xd0ea1742a84d08a0af11e1bc2782f0192323644c816a2d35a4b45682ac554aa4f21e33c4784f0193324644c81572aa550a714c296528a494728a330658ca1922dc5b0b51682b8558aa1522a0538a50f81ec3d0790ce198328640bc1702d8590b015c2a83f07c0f41b0340660c41802003c0700d819),(recBits% 11 0x1a1d4368650ba1342283d06786f05e0323644c81692d1556aa954aa83c878cf0194320560aa95429c534a5949290518a28cc196328640b716c2d0570ac1542a4540a70f81e83c8780d0198328640bc16c2d0570ac1542003f07c0f41a8340660c81882f05c0b41102104007c0f01d03806c0d019)]
theorem table2_0 : correct roots z2.1 d2_0 k2_0 = true := by decide +kernel
theorem single2_0 : fast roots z2.1 z2.2 d2_0 k2_0 1 = true := by decide +kernel
def q2_0 := quick z2.1 z2.2 d2_0 k2_0 2
theorem step2_0_0 : (pairRows.take 40).all q2_0 = true := by decide +kernel
theorem step2_0_1 : ((pairRows.drop 40).take 40).all q2_0 = true := by decide +kernel
theorem step2_0_2 : (((pairRows.drop 40).drop 40).take 40).all q2_0 = true := by decide +kernel
theorem step2_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q2_0 = true := by decide +kernel
theorem double2_0 : fast roots z2.1 z2.2 d2_0 k2_0 2 = true := by
  change pairRows.all q2_0 = true
  apply joinRows 40 step2_0_0
  apply joinRows 40 step2_0_1
  apply joinRows 40 step2_0_2
  exact step2_0_3
theorem checked2_0 : check roots z2.1 z2.2 d2_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table2_0 single2_0 double2_0
theorem pass2 : certify roots z2.1 z2.2 d2_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked2_0,Bool.and_self]
  · decide +kernel
theorem ready2 : ready (base roots) (OddTwo.Small.colour z2.1) z2.2 := word lab tri pass2
def z3 : ℕ × Shade := ((recBits% 11 0x384691521a4130a04407606a012124148088906a0c302600a1140220428848a21402484889010c21429051096114198290480680c016), 1)
def d3_0 : Data := ⟨![[(5, 8), (2, 3), (6, 2), (8, 6), (7, 5)], [(1, 7), (3, 6), (4, 3), (8, 0), (6, 4)], [(3, 3), (7, 0), (5, 2), (0, 7), (8, 5)], [(8, 3), (0, 5), (2, 0), (7, 6), (1, 4)]], ![[[96], [192], [20, 192]], [[24], [66], [24, 66]], [[40], [40, 65], [40, 144]], [[5], [6]]]⟩
def k3_0 : Cache := ![(recBits% 11 0x343a8650ba1542683d06786f0591b22642b4d692d15a0aad552a9550790f1993322640ac1572a8538a594a292520a3145196328648b816e2d8570ad1582ac548a714c1f03d87a0f21e0340660c81782e85c0b61642c0560aa1001f83e06c0d4198320620c01782e05a0841001e03a0700d819),(recBits% 11 0x343a8650ba1341e83505786f09e0bc0648c8d91321640b5169ad1556aa9541e33c2780c999132055cab1552a8534a614728c514660cb1943205c0b716c2d4570ac1562a4540a714a1f03c0680ce1902f05d0b61642c0560aa1001f83e0780d81a8340620c01782d0440841001f03806c0d019),(recBits% 11 0xd0da1942e85507a0d415e23c3784f0192323640b51692d0558aad551e43c6784c9992322640ac1572ac554aa14e29a530a594a29251ca28cb1922e05a8b415c2b4550a914c2943e07b0f41a0338660ca1902f05d0b816c2d0590ac1542003f07c0f41b0350660c41782e0420800f81e03a06c0d019),(recBits% 11 0x1a1b43285d09a1141de23c2782f0192322642c816a2d25a2b41552a9550790f19e23c2650c9992320560ab9552a8530a594a292520a28cc196328640b816e2d45a0ad1562a8548a714a1f03d8790f01a0328640ba1702d85a0b21602b8550800fc1e83c06a0d0198320620c01782d0420780e019)]
theorem table3_0 : correct roots z3.1 d3_0 k3_0 = true := by decide +kernel
theorem single3_0 : fast roots z3.1 z3.2 d3_0 k3_0 1 = true := by decide +kernel
def q3_0 := quick z3.1 z3.2 d3_0 k3_0 2
theorem step3_0_0 : (pairRows.take 40).all q3_0 = true := by decide +kernel
theorem step3_0_1 : ((pairRows.drop 40).take 40).all q3_0 = true := by decide +kernel
theorem step3_0_2 : (((pairRows.drop 40).drop 40).take 40).all q3_0 = true := by decide +kernel
theorem step3_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q3_0 = true := by decide +kernel
theorem double3_0 : fast roots z3.1 z3.2 d3_0 k3_0 2 = true := by
  change pairRows.all q3_0 = true
  apply joinRows 40 step3_0_0
  apply joinRows 40 step3_0_1
  apply joinRows 40 step3_0_2
  exact step3_0_3
theorem checked3_0 : check roots z3.1 z3.2 d3_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table3_0 single3_0 double3_0
theorem pass3 : certify roots z3.1 z3.2 d3_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked3_0,Bool.and_self]
  · decide +kernel
theorem ready3 : ready (base roots) (OddTwo.Small.colour z3.1) z3.2 := word lab tri pass3
def batch : Palette := [z0, z1, z2, z3]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
end EFL13M33Three.QuadNine.OddFour.Cells.Y6.B0
