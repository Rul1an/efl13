module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B36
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

def z36 : ℕ × Shade := ((recBits% 11 0x72042184104605c0680b01180b00504a0540221426839069432644288490820a304600a3124240448840c4184300520a21282404604c0900c818), 2)
def d36_0 : Data := ⟨![[(3, 6), (8, 4), (4, 0), (2, 1), (7, 5)], [(1, 4), (6, 1), (0, 8), (5, 6), (7, 0)], [(7, 4), (1, 1), (6, 5), (8, 6), (2, 7)], [(3, 1), (0, 3), (8, 5), (5, 4), (6, 6)]], ![[[20]], [[33], [10, 33]], [[66]], [[9], [33], [264]]]⟩
def k36_0 : Cache := ![(recBits% 11 0x69652ba554628b514a1d4368650aa1342283d05786f09e0bc0646c8990b20556aa954a9652aa50ca193322640a714d29852ca514929051ca31451e83cc788f019832c650c916c2d45a0ae15a2b0558aa15229c530a50f81ec3c8680ca1742d85a0b21602a83606a0cc1802f05c0881001f03c0740d019),(recBits% 11 0xd2ca574aa94d28a3145e8b515a2943a86d0ba1342283505786f09e0322642c8155aaa552aa14ba95528650c999029c534a61492905147a0f21e23c0660c91902e05b0b51682b8560ab1522943e07b0f41e43c0680cc1943205e0ba1702d8590b01581a8340660c41802e05a0881082003e0700d019),(recBits% 11 0x69652aa534a28b515a2943a8650aa0f41a82bc4786f0591b22642ab155aaa552a5d4b29532864cc899029a528a494828c5147a0f31e43c4780cc196328648c816e2d45a0ae15a2b0550a915029c5287b0f41e43c0660ca1902f05d0b41642c0570ac0d81a8340640c41802e05a0841001e03806c0d019),(recBits% 11 0x1a594ae8c517a2b4528750da1742a84d08a0af0de13c0648c8990b20558aad552a9530a5d4b29552864cc9191320534a614b294520a39451e83c8780cc1943245c0b51682b8560ab1542a45387c0f61e83c8670cc1943205e0ba16c2d0590ae1541b0350680cc188300440841001e03a0700d819)]
theorem table36_0 : correct roots z36.1 d36_0 k36_0 = true := by decide +kernel
theorem single36_0 : fast roots z36.1 z36.2 d36_0 k36_0 1 = true := by decide +kernel
def q36_0 := quick z36.1 z36.2 d36_0 k36_0 2
theorem step36_0_0 : (pairRows.take 40).all q36_0 = true := by decide +kernel
theorem step36_0_1 : ((pairRows.drop 40).take 40).all q36_0 = true := by decide +kernel
theorem step36_0_2 : (((pairRows.drop 40).drop 40).take 40).all q36_0 = true := by decide +kernel
theorem step36_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q36_0 = true := by decide +kernel
theorem double36_0 : fast roots z36.1 z36.2 d36_0 k36_0 2 = true := by
  change pairRows.all q36_0 = true
  apply joinRows 40 step36_0_0
  apply joinRows 40 step36_0_1
  apply joinRows 40 step36_0_2
  exact step36_0_3
theorem checked36_0 : check roots z36.1 z36.2 d36_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table36_0 single36_0 double36_0
theorem pass36 : certify roots z36.1 z36.2 d36_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked36_0,Bool.and_self]
  · decide +kernel
theorem ready36 : ready (base roots) (OddTwo.Small.colour z36.1) z36.2 := word lab tri pass36
def z37 : ℕ × Shade := ((recBits% 11 0x1c8760210c2082504205409604c054128044084908a1041a5049910a21242083104184304600a1112220430850a4144250440540a01302504806c0a814), 5)
def d37_0 : Data := ⟨![[(2, 1), (8, 4), (5, 8), (6, 0), (4, 3)], [(3, 8), (7, 0), (6, 3), (2, 2), (0, 4)], [(1, 1), (5, 4), (7, 3), (0, 8), (8, 7)], [(3, 6), (1, 0), (7, 4), (8, 2), (6, 8)]], ![[[36], [18, 36], [36, 264]], [[5], [5, 24], [5, 136]], [[34], [9, 34], [34, 257]], [[192], [258], [192, 257]]]⟩
def k37_0 : Cache := ![(recBits% 11 0x1a574aa94518a2f45a8750da1942a84d07a0af11e13c1780c9191b21640ab155aaa552a614ba9652a648c899029c530a594a29251ca31451e63c4780cc196324640b816a2b4558aa1522a0530a50f41e43c0670cc1942e85c0b41602b85606c0d41a0330640c41802f05c0b41102103e0700d81a),(recBits% 11 0x1a594ae94d18a2d4568a50ea1b43285d0aa1141e82bc4786f0192323644c81562ab554a614b294328644c814e29a52ca514828c5147a0f31e43c4780cc1943245c0b61682b8568ab1542a0538a614a1f03d87a0d0198328640ba1702d85a0b015c2b05506c0d41a0330600bc1702204007c0d019),(recBits% 11 0x34ae94d28a2f45a8ad14a1b43285d07a0d415e23c3782f0192323640ab155aa952ea554a194326648c899029a530a594928e518a28f31e43c0660cb1943205c0b716c2d0570ad15229c5287c0f61e83c8780d019c330650c81782e85c0b215c2b03606a0d01982f05c0b41102003e0740d019),(recBits% 11 0xd2ca554a68c516a2b4528750ca1341e82bc3782c9191b21640ab155aa9530a5d4aa94324644c814d298528a414728c5147a0f31e43c4780cc1943245c0b716c2d0570ad1582a8548a814e2983e07b0f41a0338660ca1782e85a0b21602b8560aa0d81a8340620c01782e0420800f01d03806c0d019)]
theorem table37_0 : correct roots z37.1 d37_0 k37_0 = true := by decide +kernel
theorem single37_0 : fast roots z37.1 z37.2 d37_0 k37_0 1 = true := by decide +kernel
def q37_0 := quick z37.1 z37.2 d37_0 k37_0 2
theorem step37_0_0 : (pairRows.take 40).all q37_0 = true := by decide +kernel
theorem step37_0_1 : ((pairRows.drop 40).take 40).all q37_0 = true := by decide +kernel
theorem step37_0_2 : (((pairRows.drop 40).drop 40).take 40).all q37_0 = true := by decide +kernel
theorem step37_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q37_0 = true := by decide +kernel
theorem double37_0 : fast roots z37.1 z37.2 d37_0 k37_0 2 = true := by
  change pairRows.all q37_0 = true
  apply joinRows 40 step37_0_0
  apply joinRows 40 step37_0_1
  apply joinRows 40 step37_0_2
  exact step37_0_3
theorem checked37_0 : check roots z37.1 z37.2 d37_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table37_0 single37_0 double37_0
theorem pass37 : certify roots z37.1 z37.2 d37_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked37_0,Bool.and_self]
  · decide +kernel
theorem ready37 : ready (base roots) (OddTwo.Small.colour z37.1) z37.2 := word lab tri pass37
def z38 : ℕ × Shade := ((recBits% 11 0xe40b0360209c0a813019412814468490720d4185089890820e30c510a11402484808a0c4184288500921182202a0500900b015), 0)
def d38_0 : Data := ⟨![[(2, 1), (6, 7), (1, 3), (0, 2), (7, 5)], [(3, 3), (8, 7), (6, 6), (5, 1), (7, 2)], [(6, 5), (4, 7), (3, 4), (7, 3), (8, 2)], [(1, 8), (2, 7), (5, 2), (8, 5), (0, 3)]], ![[[66], [17, 66]], [[40], [160]], [[80]], [[36], [260], [36, 65]]]⟩
def k38_0 : Cache := ![(recBits% 11 0x69652ba554a694518a2f45a8ad0ea1b42e85509a0f41a82bc3784f0191b22642c8155aaa552aa14ba9652a650c9992320538a694928e5147a0f31e43c4780cc196328640b716c2d4570ad1562a8548a714c2943e07b0f41e43c0680ce1942f05b0b415c2b05506a0cc1903105e0b81102103e0740d81a),(recBits% 11 0x34b295d2aa3145e8b514a1d43685509a1141e82bc3782f0190b20556aa954a9752ca554a194326644c814e296528a494828c5147a0f21e23c0660ca1702d85a8b415c2b0558aa15229c530a50f81ec3c8680ce1983285d0b816c2d0590b015c2b05506c0d41a0330620bc170220420800f81e03a0700d019),(recBits% 11 0x695d29a5145e8b515a294368650ba1542283505788f09e0b24644c85902ac552aa14c295528650c994e29a530a594929051ca30f41e63c8780cc1963205c0b716c2d4570ad1562a8548a814e2985287c0f61e0340660c81742e05a0b21602b83606a0cc1883005c0b41102104007c0f01d03806c0d019),(recBits% 11 0x69652aa534a28c516a1d43285d07a0d415e23c3784f05e0324646c85902ac556aa954a9852ea594a194326648c899029c534a614b29051ca30f41e63c4660cb1902e05a0ae15a2ac540a614a1f03d87a0f21e0338660c81782e85b0ae1582a8360680cc1802f05c0b4110210400700d819)]
theorem table38_0 : correct roots z38.1 d38_0 k38_0 = true := by decide +kernel
theorem single38_0 : fast roots z38.1 z38.2 d38_0 k38_0 1 = true := by decide +kernel
def q38_0 := quick z38.1 z38.2 d38_0 k38_0 2
theorem step38_0_0 : (pairRows.take 40).all q38_0 = true := by decide +kernel
theorem step38_0_1 : ((pairRows.drop 40).take 40).all q38_0 = true := by decide +kernel
theorem step38_0_2 : (((pairRows.drop 40).drop 40).take 40).all q38_0 = true := by decide +kernel
theorem step38_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q38_0 = true := by decide +kernel
theorem double38_0 : fast roots z38.1 z38.2 d38_0 k38_0 2 = true := by
  change pairRows.all q38_0 = true
  apply joinRows 40 step38_0_0
  apply joinRows 40 step38_0_1
  apply joinRows 40 step38_0_2
  exact step38_0_3
theorem checked38_0 : check roots z38.1 z38.2 d38_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table38_0 single38_0 double38_0
theorem pass38 : certify roots z38.1 z38.2 d38_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked38_0,Bool.and_self]
  · decide +kernel
theorem ready38 : ready (base roots) (OddTwo.Small.colour z38.1) z38.2 := word lab tri pass38
def z39 : ℕ × Shade := ((recBits% 11 0x721641c8160610c2082702a04b0160088910a1241e5088410620a308608a21402404508610a21030051092120230440540a4140260340600a814), 3)
def d39_0 : Data := ⟨![[(4, 8), (7, 2), (6, 5), (8, 1), (2, 7)], [(0, 2), (3, 8), (6, 7), (8, 4), (7, 5)], [(7, 1), (1, 2), (4, 0), (6, 8), (8, 5)], [(5, 8), (0, 1), (1, 0), (2, 6), (3, 2)]], ![[[20], [260], [20, 66]], [[9]], [[66], [17, 66], [66, 257]], [[36], [10, 36]]]⟩
def k39_0 : Cache := ![(recBits% 11 0x69652aa534a28b515a1d43285d0aa1341e83505788f0de0324646c89902ac556aa95429752ca50ca193322538a594a292520a31451e83cc790f119832c648c816c2d45a0ae15a2b0558aa15029c530a50f81e83c8670cc1782e85c0b61642c05606a0d0198320620c01782e05a0840f81e03806c0d019),(recBits% 11 0xd2ca554a28c516a2943a8650ba1542683d06786f05e0323644c85902ab554aa14b295528650c899029c534a594a292520a30f41e63c8788f0196328640b816e2d85a8b415c2b0558aa1522a05307c0f61e83c0680ce1983285e0ba1702d85a0b015c2b03606a0c81882f0420800f81e03a0700d81a),(recBits% 11 0x695d2aa534a28b515a294368650aa1141a82bc4784f0592323642ab155aaa552a614ba9652a650c899029c530a494728c5147a0f31e23c0658ca1923205c0b716c2d4570ad1582a8548a814e2985287c0f61e4340670c81782e85a0b01582a83606a0d0190310600bc1702d0420800f01d03806c0d019),(recBits% 11 0x34ae95529a514628b515a1d42e85509a11415e23c3784f05e0324646c85552a9550a614b295528650c9992322640a714d294524a39451e83c8788cb1943245c0b615c2b4558a915029c3d87a0f0198328640bc1742d85a0b21602b85506a0cc1903005e0b41101f03c0740d819)]
theorem table39_0 : correct roots z39.1 d39_0 k39_0 = true := by decide +kernel
theorem single39_0 : fast roots z39.1 z39.2 d39_0 k39_0 1 = true := by decide +kernel
def q39_0 := quick z39.1 z39.2 d39_0 k39_0 2
theorem step39_0_0 : (pairRows.take 40).all q39_0 = true := by decide +kernel
theorem step39_0_1 : ((pairRows.drop 40).take 40).all q39_0 = true := by decide +kernel
theorem step39_0_2 : (((pairRows.drop 40).drop 40).take 40).all q39_0 = true := by decide +kernel
theorem step39_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q39_0 = true := by decide +kernel
theorem double39_0 : fast roots z39.1 z39.2 d39_0 k39_0 2 = true := by
  change pairRows.all q39_0 = true
  apply joinRows 40 step39_0_0
  apply joinRows 40 step39_0_1
  apply joinRows 40 step39_0_2
  exact step39_0_3
theorem checked39_0 : check roots z39.1 z39.2 d39_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table39_0 single39_0 double39_0
theorem pass39 : certify roots z39.1 z39.2 d39_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked39_0,Bool.and_self]
  · decide +kernel
theorem ready39 : ready (base roots) (OddTwo.Small.colour z39.1) z39.2 := word lab tri pass39
def batch : Palette := [z36, z37, z38, z39]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready36
  · exact ready37
  · exact ready38
  · exact ready39
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B36
