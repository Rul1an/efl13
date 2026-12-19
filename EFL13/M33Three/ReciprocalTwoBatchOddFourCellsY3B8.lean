module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B8
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [76, 131, 352, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z8 : ℕ × Shade := ((recBits% 11 0x721582b0308a10c20823042042814428810921141c835061432604248410518230051092120210310610921182202a05009c0d816), 0)
def d8_0 : Data := ⟨![[(0, 3), (4, 1), (2, 7), (3, 2), (7, 5)], [(5, 8), (8, 5), (6, 4), (4, 7), (0, 6)], [(7, 8), (1, 6), (8, 2), (6, 5), (5, 7)], [(2, 2), (8, 8), (1, 4), (7, 1), (6, 7)]], ![[[17], [136], [17, 264]], [[17], [80], [17, 40]], [[160], [10, 160], [66, 160]], [[6], [258], [65, 258]]]⟩
def k8_0 : Cache := ![(recBits% 11 0x34b294d28a3145e8ad0ea1b43285509a1141e833c3784f05e0322642c81552a952ea554a194326648c814e29a530a594928e5187a0f31e4330650c91902dc5a8b415c2b4560ab1542a4540a70f81e83c0680ce1902f05c0b41602b8340660c81882f05c0881081f03c0740e01a),(recBits% 11 0x34b295528a3145e8b514a1d4368650aa1141e82bc4786f05e0324646c8990aac556aa954aa852ea594aa94328644a714d296528a414628a3d0790f119832c648b816e2d8570ad1582ac540a714c1e83c8780d0198328640bc1702d85a0ae1541b0350680c81802f05c0881082003e0700d019),(recBits% 11 0x1a574a694518a2f4568a50ea1b42a84d08a0d415e23c2782c8d90aac556aa954a9852ea58ca192322538a614a292518a28f31e43c4780cb194324640b616a2d0568ac1542a0538a614a1f03d87a0f01a0338660ca1902f05d0b41642b8560aa0d81a0320620c01782e0440841001d03806c0d019),(recBits% 11 0xd2ba554a28c517a2d43a85509a1141e82bc2782f0192322642ab1552a9550a614b295326648c814d296528a414728c3d0798f21e23c0660cb1923205c0b716c2d4570ad1562a8548a714c2943e07b0f41e43c0680ce1983285e0ba16c2c8580ae1582a83606a0cc190310600bc168220420740e01a)]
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
def z9 : ℕ × Shade := ((recBits% 11 0xe42c81606114218410460840b80cc0d41221440844a1141260428829041823004909111021c31053094124240450520981281a0300580a814), 2)
def d9_0 : Data := ⟨![[(6, 0), (7, 1), (1, 3), (5, 5), (8, 6)], [(2, 0), (3, 8), (0, 1), (1, 6), (6, 7)], [(6, 5), (4, 0), (5, 7), (8, 1), (7, 6)], [(0, 5), (2, 4), (4, 1), (8, 0), (7, 7)]], ![[[34], [34, 80]], [[5], [9], [5, 258]], [[80], [34, 80], [80, 264]], [[5], [257], [18, 257]]]⟩
def k9_0 : Cache := ![(recBits% 11 0x695d2aa534a28bd15a2943685d0aa1141e83505788f0de1324644c81562ab550a614ba9652864cc919129c534a59492905187a0f11e0330650c916c2d45a0ae1542a4538a614a1f03d87a0f21e0340670cc1943205e0ba16c2d0590b015c2b05506c0d4198320600bc1702d04407c0f01d03806c0d019),(recBits% 11 0x1a574aa94518a2f45a8ad0ea1942a84d08a0d415e1bc2780c9191b22642c81562ab554aa14c29752ca54c9191320530a594a290518a28f41e63c8788f019832c650b816c2d4570ab1542a4540a50f81ec3d0780d019c3305c0b61682c8580ac1541b0340640c41682204007c0e01a),(recBits% 11 0x34b294d28a3145a8ad14a1d43285d0aa1341e83505786f09e0b23642c8155aaa552aa14ba9652aa50c999229c534a614b292520a39461e83cc780cc1963205b8b51682b8558aa1522a0530a50f81ec3d0780d019c330640bc1742d0590b015c2a83606a0d0198320600bc1702d0440841001f03a0700d019),(recBits% 11 0x1a554a694518a2d4528750ca1742a84d07786f09e0bc0646c89902ab554aa55429752ca50ca193322640a714d298528a494828e5187a0f31e23c0660ca1923205c0b716c2d0570ad1562a8548a814e2983e07b0f01a0338640ba16c2d0590b01581b0350680cc190310600bc170220420800e01b)]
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
def z10 : ℕ × Shade := ((recBits% 11 0x3602114208230420540680b01181a825008890820d41850499131214424841061842844508910e188308600a6120230440560680c015), 4)
def d10_0 : Data := ⟨![[(5, 7), (1, 0), (4, 3), (0, 6), (7, 2)], [(1, 2), (6, 3), (0, 1), (8, 8), (7, 6)], [(4, 6), (3, 3), (6, 0), (7, 7), (8, 2)], [(5, 3), (8, 6), (3, 1), (6, 5), (2, 7)]], ![[[34], [34, 80]], [[192], [5, 192], [18, 192]], [[24], [80]], [[260], [264], [36, 264]]]⟩
def k10_0 : Cache := ![(recBits% 11 0x69652ba554a694518a2f4568a50ea1b43285509a0f419e1bc2782f0191b22642aad552a9550a5d4b29552864cc899029c534a614928e518a28f41e63c4658ca1922e05b8b615c2b0548a714c1f03d8790d019c328640bc1742d0590ac1541b0350680c81882f05a0881082003c06c0d019),(recBits% 11 0xd2ca554a694518a2d4528750ca1742683505784f0191b22642c8155aaa552aa14ba95528650c999229c534a61492905147a0f31e43c4780cc196328648b816e2d85a8b415a2b0558a914c2943e07b0f41e43c0680cc1943205e0ba16c2c8580ac1541b0340660c41802e05a0881082003e0740e01a),(recBits% 11 0x695d2aa5145e8b514a1b43285d0aa0f41a82bc4782f0192322642c81562aa550a614b29552864cc894e296528a494828c5147a0f31e43c4658ca1902e05b8b51682b8568ac1562a4540a714c2943e07a0d019c330650bc1742e05b0b21602b85606c0d41a0320620c0168220420800f81e03806c0d019),(recBits% 11 0x34b294517a2d43a86d0ca1542283d05788f09e0bc0648c8990aac556aa55429752aa50ca192322640a614b294524a394628a3d0798f21e2330658c916e2d85a8ae15a2b0548a814e2983d8790f019c330650c81782e85b0b41642b8560aa0d81a8330640c41802e05a0800f81e03806c0d019)]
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
def z11 : ℕ × Shade := ((recBits% 11 0xe40b036020941081501a02c04504a0111221440849069432644c485109210418610a1126220430850c2180290510a01282402b04c0900a814), 0)
def d11_0 : Data := ⟨![[(8, 6), (5, 7), (6, 1), (7, 8), (2, 2)], [(1, 3), (8, 2), (7, 6), (0, 1), (6, 5)], [(0, 8), (4, 2), (1, 6), (7, 3), (3, 1)], [(2, 1), (6, 2), (4, 6), (8, 8), (3, 4)]], ![[[36]], [], [[10], [24], [24, 33]], [[80], [80, 132]]]⟩
def k11_0 : Cache := ![(recBits% 11 0x69652ba554a68bd16a2b43a86d0ca1742684507788f05e0324644c81562aa550a594aa94328644c814e29a528a494828c5147a0f31e43c0658ca1902d85a0ae15a2a8548a814e1f03d87a0f21e0338660c81782e85c0b61682c8580ae1582a8360680cc190310600bc1702d0420800f81e03806c0d019),(recBits% 11 0x34b295d2aa5145e8b514a1d43686509a0f415e1bc1780c8d90b20558aad54aa8530a5d4aa94326648c899029a530a594728c5147a0f31e43c4780cc196328640b816e2d85a8b415c2b0558a914c2943e07b0f41e4340670cc1943205d0b816c2c8570ac1541b0350680cc1782e05a0881082003e0740d81a),(recBits% 11 0x1a574aa94d28a3145e8b515a2943a86d0ba1542684507a0cf11e13c1780c9191321640aa954aa8530a594aa9432864cc914e29a52ca514929051ca30f41e63c8780cb1943205c0b716c2d4568ab1542a4540a60f41e0340670cc1902f05d0b41642c05706a0cc1802f05c0881081f03c0740d81a),(recBits% 11 0x1a554a694518a2d4568650ba1542683d06a0af11e1bc2780c9191b22642c8155aaa552aa14ba9652a650c814e29a530a514828e514798f11e032c650c81702d85a8ae15a2b0558a91502985287b0f21e0340670ca1782e85b0b41642c0560aa0d0198320600bc1702d0440841001f03a0700d81a)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B8
