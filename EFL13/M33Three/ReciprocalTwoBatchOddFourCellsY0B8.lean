module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y0.B8
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [7, 200, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z8 : ℕ × Shade := ((recBits% 11 0x3a0b40e80a8108a1041380ac8d20a40422829042043046008891021230450089110218310610a4140250470640a81482804a0900f01d), 2)
def d8_0 : Data := ⟨![[(6, 7), (4, 0), (8, 3), (2, 1), (5, 6)], [(0, 5), (7, 4), (4, 7), (5, 8), (8, 6)], [(8, 4), (1, 1), (2, 7), (7, 0), (6, 6)], [(7, 6), (1, 8), (6, 4), (0, 7), (3, 0)]], ![[[36], [68], [24, 68]], [[17], [33], [24, 33]], [[258], [68, 258]], [[10], [65], [65, 130]]]⟩
def k8_0 : Cache := ![(recBits% 11 0x34b295d29a514628ad14a1d43685509a1141a82ad45a6b414c29652aa514728d518a2d4528950ea19429e33c4784ac15529c534a614b292520a38f31e43c0650c91902d85a0ad1562a8540a714c2943d87a0f01a0330640bc1742e05a0b21602b8550800f81e83c06c0d41a0330620c01702d),(recBits% 11 0x34ae95529a2d4568a50da1942e85508a0f4196a2d35a0a614ba96528a3946a8c512a21439e43c4784ac1572ac554aa14e29a530a594a292520a39461e83c4780cc194324640b816c2d45a0ae1582ac550a914e1ec3c8780d019c3285e0ba1682c8560800fc1f03c06c0d4198320620c01782e),(recBits% 11 0x69652ba554a68c517a2b43a86509a1141e832d45a4b456829852aa514728c514a2543a853c6788f09e02ae554aa14d298528a394628a3d0798f21e23c0660cb1943205c0b51682b8568ac1542a4540a714c1ec3d0790f01a0338650c81782e85c0b21602b8560aa1001f83d06c0d4190310600bc1702d),(recBits% 11 0x1a574aa94d28a3145e8b514a1b43285509a0f41a82ad45a6b4968a9852ea594aa8e51aa3144a8750c790f19e13c0560ab9552a8538a694a28c5147a0f31e43c4780cb194324640b716c2d45a0ae15a2b0550a914c2943d87a0f21a0338660ca1902f05d0b41642b85507e0f41e0340640bc1702d)]
theorem table8_0 : correct roots z8.1 d8_0 k8_0 = true := by decide +kernel
theorem single8_0 : fast roots z8.1 z8.2 d8_0 k8_0 1 = true := by decide +kernel
def q8_0 := quick z8.1 z8.2 d8_0 k8_0 2
theorem step8_0_0 : (pairRows.take 40).all q8_0 = true := by decide +kernel
theorem step8_0_1 : ((pairRows.drop 40).take 40).all q8_0 = true := by decide +kernel
theorem step8_0_2 : (((pairRows.drop 40).drop 40).take 40).all q8_0 = true := by decide +kernel
theorem step8_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q8_0 = true := by decide +kernel
theorem double8_0 : fast roots z8.1 z8.2 d8_0 k8_0 2 = true := by
  change pairRows.all q8_0 = true
  apply joinRows 40 step8_0_0
  apply joinRows 40 step8_0_1
  apply joinRows 40 step8_0_2
  exact step8_0_3
theorem checked8_0 : check roots z8.1 z8.2 d8_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table8_0 single8_0 double8_0
theorem pass8 : certify roots z8.1 z8.2 d8_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked8_0,Bool.and_self]
  · decide +kernel
theorem ready8 : ready (base roots) (OddTwo.Small.colour z8.1) z8.2 := word lab tri pass8
def z9 : ℕ × Shade := ((recBits% 11 0x3a074054184702a0340448484d05208408608c0912216414820c2180288508a0120214308600a4144240470640c01502904c0780e81c), 4)
def d9_0 : Data := ⟨![[(7, 6), (8, 1), (1, 2), (6, 7), (2, 3)], [(8, 7), (0, 6), (7, 2), (3, 1), (1, 3)], [(6, 5), (5, 8), (2, 2), (4, 0), (7, 7)], [(0, 0), (4, 7), (6, 1), (8, 6), (3, 2)]], ![[], [[10], [129]], [[48], [132], [48, 132]], []]⟩
def k9_0 : Cache := ![(recBits% 11 0x69652ba554a28bd16a2943a86d0aa1342283d055a8b4d692d152ea594aa8e51aa2d44a8850e790f11e12ac554aa14e296528a394628a3d0798f21e23c0660ca1923205b8b61682b8568ab1542a4540a614a1ec3d0790f019c330650bc1742d0590b015c2b05507e0f81e83c06c0d4198310600bc1702d),(recBits% 11 0x1a594aa94d18a2f45a8ad0da1942e84d08a0eb5169ad15a0a614ba95528a3545a8a512a14f21e33c4780ac1572ac554aa14d29852ca514828e5147a0f31e43c4780cc1943245c0b616a2d0568ac1562a8548a814a1e83c8780d019c330640b816c2d0590b015c2a84007c0f41e0340640c41782d),(recBits% 11 0x69652ba554a28c515a2943a86d0ca1742a84d08a0f419692d15a0a5d4a28d518a2d4428750ca14f21e33c4560ab95529c534a614929051ca30f41e432c650c81702dc5a0ae1582a8548a814a1f03d0790f01a0328640bc1702d85a0b215c2a84007e0f41b0350680cc190310600bc1702d),(recBits% 11 0x1a554a694518a2d4568750ca1742a84d07a0cb5169ad25a0a614ba9652aa514728d518a2d45289510a18f21e13c0560ab9552a8538a694b294524a41461e83cc790f0196328640b816e2d45a0ae15a2b0558a814e2983d87a0f01a0330640bc1742d0590b015c1f83e07a0f01a0330640c01782e)]
theorem table9_0 : correct roots z9.1 d9_0 k9_0 = true := by decide +kernel
theorem single9_0 : fast roots z9.1 z9.2 d9_0 k9_0 1 = true := by decide +kernel
def q9_0 := quick z9.1 z9.2 d9_0 k9_0 2
theorem step9_0_0 : (pairRows.take 40).all q9_0 = true := by decide +kernel
theorem step9_0_1 : ((pairRows.drop 40).take 40).all q9_0 = true := by decide +kernel
theorem step9_0_2 : (((pairRows.drop 40).drop 40).take 40).all q9_0 = true := by decide +kernel
theorem step9_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q9_0 = true := by decide +kernel
theorem double9_0 : fast roots z9.1 z9.2 d9_0 k9_0 2 = true := by
  change pairRows.all q9_0 = true
  apply joinRows 40 step9_0_0
  apply joinRows 40 step9_0_1
  apply joinRows 40 step9_0_2
  exact step9_0_3
theorem checked9_0 : check roots z9.1 z9.2 d9_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table9_0 single9_0 double9_0
theorem pass9 : certify roots z9.1 z9.2 d9_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked9_0,Bool.and_self]
  · decide +kernel
theorem ready9 : ready (base roots) (OddTwo.Small.colour z9.1) z9.2 := word lab tri pass9
def z10 : ℕ × Shade := ((recBits% 11 0x1d03a02a1c22843042054056408450520940e604889102144248410620a308600a214228049091108184290510a0124240460640ac0f01c), 2)
def d10_0 : Data := ⟨![[(3, 5), (2, 8), (4, 1), (6, 4), (8, 0)], [(7, 7), (5, 4), (6, 5), (3, 3), (1, 1)], [(8, 5), (0, 7), (7, 4), (2, 0), (5, 8)], [(0, 3), (7, 5), (8, 7), (4, 6), (6, 0)]], ![[[12], [260], [12, 144]], [[40], [66], [12, 66]], [[129], [129, 260]], [[65], [144]]]⟩
def k10_0 : Cache := ![(recBits% 11 0x34ae95529a2f4528650ba1542283d06a0ab4d68ad0530a5d4b29451ca354628b514a254428750a790f11e13c0560ab15429c530a594a29251ca31451e83cc788cc196328648b816e2d85a0ad1582ac550a91502985287c0f61e4340670c81782e85b0b41642b0550800f81b0350680c01782e),(recBits% 11 0x34b295529a5145e8b515a294368650aa1342283d06a0ab5169ad25a2a614ba9652aa354628b512a2143a863c878cf01582aa550a694b292520a31451e83cc780cc1942e05b8b61682b4560aa15029c5287c0f41e43c0680ce1983285c0b61682c8580ae1542003e0780d0198320620bc1702d),(recBits% 11 0x69652ba554a68c516a2b43a86d0ba1342283ad45a2b414c295528a3946a8b514a21429e33c4784f01582ac554aa14e29a530a514929051ca28f31e43c4658ca1902d85a8b41582ac550a814e2943e07b0f41e43c0680cc1902f05d0b816c2d0590b01542003d0780d41a0330640c41782d),(recBits% 11 0x34b294d28a3145e8ad14a1d43685d0aa13422832d25a0a614ba96528a394628a512a21439e33c4784f01572ac554a694b29451ca30f41e43c0660cb1923205c0b616a2d0568ac1562a8548a814e2983e07a0f21e0340650c81782e05b0b215c2b04007e0f81e83c06c0d41a0330640c01782e)]
theorem table10_0 : correct roots z10.1 d10_0 k10_0 = true := by decide +kernel
theorem single10_0 : fast roots z10.1 z10.2 d10_0 k10_0 1 = true := by decide +kernel
def q10_0 := quick z10.1 z10.2 d10_0 k10_0 2
theorem step10_0_0 : (pairRows.take 40).all q10_0 = true := by decide +kernel
theorem step10_0_1 : ((pairRows.drop 40).take 40).all q10_0 = true := by decide +kernel
theorem step10_0_2 : (((pairRows.drop 40).drop 40).take 40).all q10_0 = true := by decide +kernel
theorem step10_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q10_0 = true := by decide +kernel
theorem double10_0 : fast roots z10.1 z10.2 d10_0 k10_0 2 = true := by
  change pairRows.all q10_0 = true
  apply joinRows 40 step10_0_0
  apply joinRows 40 step10_0_1
  apply joinRows 40 step10_0_2
  exact step10_0_3
theorem checked10_0 : check roots z10.1 z10.2 d10_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table10_0 single10_0 double10_0
theorem pass10 : certify roots z10.1 z10.2 d10_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked10_0,Bool.and_self]
  · decide +kernel
theorem ready10 : ready (base roots) (OddTwo.Small.colour z10.1) z10.2 := word lab tri pass10
def z11 : ℕ × Shade := ((recBits% 11 0x3a0b405428450861041282302603b204868450820a412821029813004448590620a2844808a112218310610a41442804a090114220330520a013024), 2)
def d11_0 : Data := ⟨![[(5, 8), (3, 0), (1, 4), (8, 1), (6, 5)], [(1, 1), (7, 0), (3, 4), (6, 7), (2, 5)], [(0, 1), (7, 4), (5, 7), (6, 0), (8, 3)], [(0, 7), (4, 1), (7, 6), (2, 4), (8, 0)]], ![[[66], [66, 264]], [[130], [9, 130], [12, 130]], [[33], [96]], [[20], [260], [17, 260]]]⟩
def k11_0 : Cache := ![(recBits% 11 0xd2ca554a28c516a2b4528750ba1542683d065a8b4d692d1530a5d4b295528a3946a8b514a254428750ca14f19e23c255cab1552a8534a594828e518a28f41e63c8660cb1942e05b0b515c2b4558a91502983e07b0f41e0340670cc1943205d0b61682c8580ae1582a84007e0f81b0350640c01782d),(recBits% 11 0x696529a5145e8b515a2943a86d0ca1742684507a0d4156a2d35a4b414ba96528a3946289510a1d429e43c4784f01562aa550a714c296524a394628a3d0798f21e0330658c91902dc5b0b515c2b4560ab1522a0530a50f81ec3c8780cc1943205d0b816c2c8580ae1582a83f07a0f01b0350660c01702d),(recBits% 11 0x695d29a5145e8b515a294368650ba1542283d065a8b4d692d052ea594a28e51aa2944a8850e784f01582ac554aa14e29852ca514928e5187a0f11e0330658c91902e05b8b515c2b4558aa1522a03e07b0f41e43c0680ce1943205e0ba1702d85a0b015c2b04007e0f81e83c06a0d0198320620c01782e),(recBits% 11 0x1a574aa94d15a294368650ba1542283d065a8b4d6829852aa514728d516a25442863c878cf11e13c0560ab1552a8538a694c296528a494828c3cc790f019832c650c91902e05b0b415c2b4558aa15229c5307c0f61e0340660bc1742e05a0b21602b84007c0f41e03606a0d0198320620c01782e)]
theorem table11_0 : correct roots z11.1 d11_0 k11_0 = true := by decide +kernel
theorem single11_0 : fast roots z11.1 z11.2 d11_0 k11_0 1 = true := by decide +kernel
def q11_0 := quick z11.1 z11.2 d11_0 k11_0 2
theorem step11_0_0 : (pairRows.take 40).all q11_0 = true := by decide +kernel
theorem step11_0_1 : ((pairRows.drop 40).take 40).all q11_0 = true := by decide +kernel
theorem step11_0_2 : (((pairRows.drop 40).drop 40).take 40).all q11_0 = true := by decide +kernel
theorem step11_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q11_0 = true := by decide +kernel
theorem double11_0 : fast roots z11.1 z11.2 d11_0 k11_0 2 = true := by
  change pairRows.all q11_0 = true
  apply joinRows 40 step11_0_0
  apply joinRows 40 step11_0_1
  apply joinRows 40 step11_0_2
  exact step11_0_3
theorem checked11_0 : check roots z11.1 z11.2 d11_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table11_0 single11_0 double11_0
theorem pass11 : certify roots z11.1 z11.2 d11_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked11_0,Bool.and_self]
  · decide +kernel
theorem ready11 : ready (base roots) (OddTwo.Small.colour z11.1) z11.2 := word lab tri pass11
def batch : Palette := [z8, z9, z10, z11]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready8
  · exact ready9
  · exact ready10
  · exact ready11
end EFL13M33Three.QuadNine.OddFour.Cells.Y0.B8
