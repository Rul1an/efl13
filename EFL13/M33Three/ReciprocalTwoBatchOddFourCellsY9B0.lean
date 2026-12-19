module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B0
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [224, 292, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z0 : ℕ × Shade := ((recBits% 11 0x390720522a4324a48c90811015c122142484505a064084488810921041c610c014622431051094124240440600a8140250480580700d), 2)
def d0_0 : Data := ⟨![[(8, 0), (7, 1), (0, 7), (5, 3), (4, 8)], [(1, 4), (6, 7), (8, 5), (5, 1), (3, 0)], [(4, 6), (6, 1), (2, 3), (8, 8), (7, 7)], [(5, 6), (2, 8), (7, 0), (3, 7), (8, 4)]], ![[[17], [33], [33, 130]], [[10], [258], [80, 258]], [[132], [65, 132], [132, 258]], [[40], [132], [24, 132]]]⟩
def k0_0 : Cache := ![(recBits% 11 0x1a1d43686509a11419562ab554aa14c29752ca5146a8c514a2544285326648c89582ae558aa95429c530a594a290518a28f21e23c0650c91902b8560ab1542a45307b0f41e43c0670cc1943205d0b61682c0550800fc1f03c06c0d41a0330640c41702d0440841001f03a0700d0190260480800f),(recBits% 11 0x343a85d09a1141a82aab554aa55429852ea594aa9451ca354628b512a2143285326648c81582ae550a714d298524a414728a3d0788f0194324640ae1582ac538a614a1ec3d0790d019c330650c81782e85c0b215c2b05507c0f41e0350660c01782e05a0841001f03a0700d81a02604808810),(recBits% 11 0x343a8650aa1341e83505556aa954aa852ea554628b514a2143a8650a650c99922b055caa14e29a528a494728a3d0798f21e2330650c91902b8568ac1562a8548a814e2985287c0f61e83c8680ce1942e85c0b61642c0570800fc1e03606a0d0198320620c01702d0440840f81e03a0700d01902604808810),(recBits% 11 0x34368650ba1542283d06a0aab154aa8530a5d4728d514a254428650a650c9991320560ab9562a8538a694c296528a494828e5147a0f31e43c4660ca15c2b4560ab1522a05307a0f21e0340670cc1902f05c0b61682c8580ae1582a84007c0f01b0340660c81882f05c0b41102103c0700d81902604808810)]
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
def z1 : ℕ × Shade := ((recBits% 11 0xe4092302a04c0880d015c138170088910a1340c810a1110216414608c0144228448870c61482884a090118228440640c0140250480640c00e), 6)
def d1_0 : Data := ⟨![[(5, 0), (7, 3), (2, 7), (8, 5), (4, 2)], [(2, 4), (5, 5), (0, 1), (1, 2), (8, 8)], [(8, 4), (3, 7), (6, 3), (7, 2), (5, 1)], [(3, 2), (8, 3), (4, 0), (6, 5), (7, 4)]], ![[[48], [12, 48], [48, 258]], [[3], [33], [6, 33]], [[40], [40, 65]], [[80], [9, 80]]]⟩
def k1_0 : Cache := ![(recBits% 11 0x343a85d0aa1341e83505558aad552a8530a5d4a28e51aa3144a8750a64cc9191320560ab9552a8538a694c296528a414728c514798f219832c650c915c2b4560ab1522a0538a60f61e83c8780ce1943205c0b61682c0560aa1001e83c06c0d41a0330640c41802f05a0881081e03a0700d0130240440800f),(recBits% 11 0x343285d0aa1141a82aac556aa954aa852ea594aa8e518a2d45289510a14ca193324644ac1572aa530a594a292518a28f41e63c8780cc196328570ac1542a05287b0f41e43c0680ce1983285e0b81682c8580ac1542003f07c0d8198320620c01702d0440800f81d03806809810),(recBits% 11 0xd0ea1b43284d08a0f419562aa550a614b295528a394628b514a2543a8650a650c99912ae554aa14e29a52ca514928c514798f11e032c650ad1582ac550a814e2985287c0f61e83c0680ce198328640bc1742e05b0b41642c0570aa1001f83e0780d41a0320620c01682204207c0f01d03806c0d01902604808810),(recBits% 11 0x68750da1942a84d08a0f41555aaa552a5d4b295528a3545a8a50ea1942991320560ab1552a8538a614b294524a39461e83cc780cb194324570ad1582ac550a915029c530a50f81ec3c8680ce1943205e0b61682c8580ac1542003e07a0d81a8340660c41802f0440841001e03a0700d0190240440800f)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x720d22a41242034054468490820a41281902a04284504a0111220420830c314428445089110214420620a4144248480640c4180290480680a80f), 6)
def d2_0 : Data := ⟨![[(5, 2), (3, 3), (7, 1), (4, 5), (8, 7)], [(8, 4), (5, 5), (6, 8), (7, 3), (3, 0)], [(2, 8), (4, 1), (0, 5), (7, 4), (8, 3)], [(2, 0), (8, 8), (1, 5), (6, 2), (5, 4)]], ![[], [[136]], [[132], [18, 132]], [[6], [258], [65, 258]]]⟩
def k2_0 : Cache := ![(recBits% 11 0x686d0ca1742a84507a0d415562ab550a614aa9451ca3545a8a510a1942992322640ac1572ac550a714d296528a494828e518a28f41e43c4660cb1942b4560ab1522a05387c0f41e0340660ca1902f05c0b41642b8560aa0fc1f03c06c0d41a0310600b41102104007c0f01d03806c0d0130240440800f),(recBits% 11 0x1a1b43285d09a1141e832a9550a614b29451ca3145a8a512a1d4328532864cc89902b0554aa14e29a52ca51492905187a0f31e032c650c815c2b4560aa15229c5287b0f41e4340670cc1943205e0b816c2d0580ae1582a83f07c0f41e0350680cc1903005e0b8168220420800f81d03806c0d0190260480800f),(recBits% 11 0x686d0ca1742a84506a0aab1552a9530a554728c516a2944a8650a650c999232055cab15529c534a614a292518a28f41e63c8660cb194324640ae15a2b0558aa1502985287c0f41e0340670cc1742e05a0b21602a84007e0f81e83606a0d0198320620c01682204007c0e81c03404c09010),(recBits% 11 0xd0ea1b42684507a0aab155aaa550a614ba9551ca3545a8a512a2143a8650a650c9191320560ab15529c52ca514728c514798f21e032c650c91902b4558aa15029c530a50f61e83c8780d019c330650bc1742d85a0b21602b8560800fc1f03d06c0cc190310600bc1702d04207c0e81b03404c0900f)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x1c839029049181502603b8270088909a0840c814a11412244448810618028c4508911021442061096118228440640c4148280340580a00d), 6)
def d3_0 : Data := ⟨![[(8, 7), (5, 0), (2, 1), (4, 4), (3, 5)], [(8, 5), (2, 3), (5, 4), (6, 8), (7, 2)], [(7, 7), (1, 5), (8, 0), (6, 3), (0, 1)], [(7, 0), (8, 4), (3, 7), (6, 2), (4, 5)]], ![[[20], [48]], [[132]], [[66], [130], [17, 66]], [[24], [136]]]⟩
def k3_0 : Cache := ![(recBits% 11 0x1a1d4368650ba1342283d06554aa55429852ea554a28e51aa2d45289510a1d43285328648c89902b055caa94e29a530a514928e518a28f41e032c650c815c2b4560a915029c5287a0f21e0340640bc1702d85a0b215c2b03f07a0f01a8340660c81802f05a0880f81e0380680c8130240440800f),(recBits% 11 0x1a1d4368650ba1341e832ab552aa14b29451aa3145a8a510a1d43285328648c89902b0558aa14e29852ca514928c5147a0f31e23c0660c91902b8568ab1542a4540a50f61e83c8780d019c330640bc1702d85a0b21602b8560aa1001f83e0780d81a8340640c41802f05c0b41102103c0740e01b0240440800f),(recBits% 11 0x343a86d0aa1141a82aac556aa954a9852ea594aa8d518a2143a86328648c89902b0558aa94e29451ca31451e63c8788f019832c650c91902b8568ac14e2985287c0f61e83c8780d019c328640bc1742e05a0b015c2b04007e0f81e83c06c0d01903005c0b4110210400780e01b0320480880f),(recBits% 11 0x68750da1942a84d08a0f415562ab530a5d4b29551ca354628b512a2143a86324644c81582aa550a714c296524a39451e63c8788f019832c648c815c2b4558aa1522a0538a614a1e43c0670cc1942e85c0b61682c0560aa1001f83d0780d81a8330640c41802e0440841001e03806c0d0190260440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B0
