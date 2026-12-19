module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B60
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

def z60 : ℕ × Shade := ((recBits% 11 0x1c85606c04238150260440680aa0d1122144084908a0d2845009810a212418610c11442484889010c210308600a212c2202a0500640c017), 0)
def d60_0 : Data := ⟨![[(2, 4), (1, 1), (6, 8), (7, 5), (8, 2)], [(3, 6), (6, 2), (5, 1), (8, 5), (4, 7)], [(1, 4), (6, 7), (5, 2), (7, 1), (0, 3)], [(2, 5), (7, 3), (3, 2), (0, 7), (8, 1)]], ![[], [[48], [80], [40, 80]], [[65], [65, 160]], [[136]]]⟩
def k60_0 : Cache := ![(recBits% 11 0xd2ba534a28bd16a2b4368650aa1141e83505788f05e0324642c81562aa552aa14c29652a650c899029c534a51492905187a0f31e43c4780cc196328648b816e2d85a8ae15a2b0550a914e2985287c0f61e83c8780ce1983285e0ba1682c8580ae1541b0340640c41802f05c0b4110210400740e01a),(recBits% 11 0x69652aa534628b515a2943285d0aa1341e833c4786f09e0324646c85902ab554aa54c29752ca54c919029c534a614929051ca28f31e2330658c916e2d45a0ae15a2ac550a914c2943d87a0f219c330640ba1702d85a0b01582a8360680cc1883005e0b81102104007c0f01d03806c0d019),(recBits% 11 0xd2ca574aa94d28a3145e8b515a2943a86d0ca1141e83505788f09e0324642c81562aa550a614b295528650c9992320538a694c29051c7a0f31e23c0660cb1922e05b8b415c2b4558a814c2943d87a0f21e0340670ca1902f05d0b816c2b8560aa0d81a8340660c01782e05a0841001f03806c0d019),(recBits% 11 0x1a574a694517a2d4568650ba1541e83505788f0de13c0648c8d91320558aa14c29752c650c9992322538a694c296528a494728c5147a0f31e43c4780cc196324640b816c2d4570ad1582ac550a914e2983e07b0f01a0338650bc1742e05b0b415c2b05506c0d41983105c0b4110210400740d81a)]
theorem table60_0 : correct roots z60.1 d60_0 k60_0 = true := by decide +kernel
theorem single60_0 : fast roots z60.1 z60.2 d60_0 k60_0 1 = true := by decide +kernel
def q60_0 := quick z60.1 z60.2 d60_0 k60_0 2
theorem step60_0_0 : (pairRows.take 40).all q60_0 = true := by decide +kernel
theorem step60_0_1 : ((pairRows.drop 40).take 40).all q60_0 = true := by decide +kernel
theorem step60_0_2 : (((pairRows.drop 40).drop 40).take 40).all q60_0 = true := by decide +kernel
theorem step60_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q60_0 = true := by decide +kernel
theorem double60_0 : fast roots z60.1 z60.2 d60_0 k60_0 2 = true := by
  change pairRows.all q60_0 = true
  apply joinRows 40 step60_0_0
  apply joinRows 40 step60_0_1
  apply joinRows 40 step60_0_2
  exact step60_0_3
theorem checked60_0 : check roots z60.1 z60.2 d60_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table60_0 single60_0 double60_0
theorem pass60 : certify roots z60.1 z60.2 d60_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked60_0,Bool.and_self]
  · decide +kernel
theorem ready60 : ready (base roots) (OddTwo.Small.colour z60.1) z60.2 := word lab tri pass60
def z61 : ℕ × Shade := ((recBits% 11 0xe42c8160a114218250460840981101180a8044683906a0c28450498105208288508a01222404508910a1843005209211c1502804c06c0b015), 3)
def d61_0 : Data := ⟨![[(3, 0), (1, 1), (7, 6), (4, 7), (0, 5)], [(6, 8), (8, 2), (0, 0), (2, 5), (7, 4)], [(6, 5), (8, 0), (2, 2), (5, 8), (1, 4)], [(8, 8), (5, 5), (4, 1), (3, 2), (6, 7)]], ![[[10], [10, 80]], [[132], [192], [5, 192]], [[6], [66], [33, 66]], [[40], [17, 40], [40, 257]]]⟩
def k61_0 : Cache := ![(recBits% 11 0x1a594ae94d18a2d4568a50ea1b43285508a0f415e23c3782f0192323640ab155aa9530a5d4a994322640a714d298520a394628a3d0790f1198328648b816e2d85a8b415c2b4550a814e2985287c0f41e4340660ca1902f05c0b415c2b05506a0d01802f05c0881082003c0700d019),(recBits% 11 0x1a594ae95528a3145a8a50ea1b43285509a11415e1bc2646c8990b20556aa954a95528650c9992322538a694b292520a30f41e63c4780cc196328648c81702d85a8b415c2b4560ab1542a4540a50f81ec3d0790f0198328640bc1742e05a0b21602b0360680cc1903005c0b41102003e0740d019),(recBits% 11 0x69652ba554a28c517a294368650aa1342283d05788f0de0b24644c85902ac554aa55429852ea50ca193324644a694c292520a39461e83c8780cc194324640b816a2d0560ab1542a4530a50f81ec3d0790f019c328640ba16c2d0590ae1582a8350680cc1802f05c0b40f81e03a0700d019),(recBits% 11 0x34b295529a2f45a8ad0ea1b43285d09a11419e13c1780c9191b20558aa954a9852ea594aa94326644c814d29852ca514828e518a28f41e63c0650c81702dc5b0b415c2b4560aa15229c5287c0f21e0340670ca1902f05b0b41642c05606c0d01903105e0b8168220420800f81d03806c0d019)]
theorem table61_0 : correct roots z61.1 d61_0 k61_0 = true := by decide +kernel
theorem single61_0 : fast roots z61.1 z61.2 d61_0 k61_0 1 = true := by decide +kernel
def q61_0 := quick z61.1 z61.2 d61_0 k61_0 2
theorem step61_0_0 : (pairRows.take 40).all q61_0 = true := by decide +kernel
theorem step61_0_1 : ((pairRows.drop 40).take 40).all q61_0 = true := by decide +kernel
theorem step61_0_2 : (((pairRows.drop 40).drop 40).take 40).all q61_0 = true := by decide +kernel
theorem step61_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q61_0 = true := by decide +kernel
theorem double61_0 : fast roots z61.1 z61.2 d61_0 k61_0 2 = true := by
  change pairRows.all q61_0 = true
  apply joinRows 40 step61_0_0
  apply joinRows 40 step61_0_1
  apply joinRows 40 step61_0_2
  exact step61_0_3
theorem checked61_0 : check roots z61.1 z61.2 d61_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table61_0 single61_0 double61_0
theorem pass61 : certify roots z61.1 z61.2 d61_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked61_0,Bool.and_self]
  · decide +kernel
theorem ready61 : ready (base roots) (OddTwo.Small.colour z61.1) z61.2 := word lab tri pass61
def z62 : ℕ × Shade := ((recBits% 11 0xe42c830860941081701602301600a01112204248450820d284504a0133210418828c214228049091114220430851081802885008c110150290500980d014), 1)
def d62_0 : Data := ⟨![[(2, 0), (6, 4), (0, 8), (4, 2), (8, 7)], [(1, 3), (0, 0), (7, 8), (3, 6), (5, 2)], [(7, 0), (2, 2), (6, 5), (5, 8), (8, 4)], [(4, 8), (3, 0), (1, 6), (7, 4), (6, 2)]], ![[[80]], [[40]], [[260]], [[18], [18, 192]]]⟩
def k62_0 : Cache := ![(recBits% 11 0x1a554a694517a2d45686d0ba1542283505788f0de13c0648c8d91321640ab155aaa552aa14ba9652a648c814e29a530a51492905147a0f21e0330658ca1923205c0b716c2d4570ad1582ac550a814c2943e07a0f21e0340660ca1782e05b0b21582a8350680cc190310600b4110210400740e01a),(recBits% 11 0x34aa94d28a3145e8b515a2943a86d0ba1342283bc4786f0591b21640ab154aa8530a5d4aa9432864cc9191320538a694c296524a39451e63c8788f01943245b0b51682b4560ab15029c5287c0f41e43c0680ce1983285e0ba1702c8580ae1541b0340660c41782d0440841001f03a0700d819),(recBits% 11 0x695d2aa5145e8a50ca1742a84507a0d415e23c3782c9191321558aad54a9852ea58ca193322640a714d296528a494828c514790f11e0330650c91902e05b0b415c2ac550a914e2985287c0f61e83c8780d019c330640bc1742e05b0b21602b05506c0d41a0330640c01782e05a0841001e03a0700d819),(recBits% 11 0x695d2aa514628bd16a2b4528750da1742684507a0d415e13c1780c9191321640ab1552a8530a594aa94326648c894d296528a414628a3d0790f119832c650c81702dc5a8b415c2b4558aa1522a0538a614a1f03d87a0d019c330650bc1742c8580ae1581b0350640c41782d04407c0f01d03806c0d019)]
theorem table62_0 : correct roots z62.1 d62_0 k62_0 = true := by decide +kernel
theorem single62_0 : fast roots z62.1 z62.2 d62_0 k62_0 1 = true := by decide +kernel
def q62_0 := quick z62.1 z62.2 d62_0 k62_0 2
theorem step62_0_0 : (pairRows.take 40).all q62_0 = true := by decide +kernel
theorem step62_0_1 : ((pairRows.drop 40).take 40).all q62_0 = true := by decide +kernel
theorem step62_0_2 : (((pairRows.drop 40).drop 40).take 40).all q62_0 = true := by decide +kernel
theorem step62_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q62_0 = true := by decide +kernel
theorem double62_0 : fast roots z62.1 z62.2 d62_0 k62_0 2 = true := by
  change pairRows.all q62_0 = true
  apply joinRows 40 step62_0_0
  apply joinRows 40 step62_0_1
  apply joinRows 40 step62_0_2
  exact step62_0_3
theorem checked62_0 : check roots z62.1 z62.2 d62_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table62_0 single62_0 double62_0
theorem pass62 : certify roots z62.1 z62.2 d62_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked62_0,Bool.and_self]
  · decide +kernel
theorem ready62 : ready (base roots) (OddTwo.Small.colour z62.1) z62.2 := word lab tri pass62
def z63 : ℕ × Shade := ((recBits% 11 0xe42c836061142081501a02c04602c0141a224248450820e418508a094026042c8310518428850892120220428840c21802984904e0640c016), 3)
def d63_0 : Data := ⟨![[(7, 0), (0, 2), (5, 7), (4, 1), (6, 4)], [(4, 5), (5, 0), (8, 8), (7, 2), (0, 1)], [(3, 2), (7, 1), (2, 6), (1, 7), (6, 0)], [(8, 1), (2, 2), (3, 7), (1, 6), (6, 5)]], ![[[17], [48], [80]], [[17], [160], [17, 160]], [[10], [132], [10, 132]], [[264], [18, 264]]]⟩
def k63_0 : Cache := ![(recBits% 11 0x69652ba554a694518a2f45a8ad0da1942e85509a11415e1bc2782c9191b21556aa954a9852ea54c899029a530a594a29051ca28f11e0330658c91902e05b8b51682b8558aa1522a05287c0f41e43c0680cc1943205e0b81682c85706c0d41a0330620c01782d0440841001f03c0700d819),(recBits% 11 0x34b295d29a3145e8a50ea1b42e85508a0d415e23c2782f0192320558aa954aa8530a594aa9432864cc919129c534a594a29051ca31451e83cc790cc196328640b816e2d8568ac1542a0538a50f81ec3d0790d019c3285e0b816c2c05706c0d41a0320600b8168220420800f81e03806c0d019),(recBits% 11 0x1a594ae95529a2f4568a50ea1942e85509a0f41a82bc3784f0192323644c81562ab554a614a192322640a614b294520a31451e83cc790f11e0330658c91702dc5a8b415c2b0550a915029c530a50f81ec3d0790d019c328640bc1702d8580ae1582a8340660c41802f05c0880f81e03a0700d019),(recBits% 11 0xd2ba534628bd16a1d43285d09a11419e1bc2782f0192323644c85902ac556aa55429852ea50c9991320530a594a28e518a28f41e63c8788f0198324640b716c2d0570ac1562a4540a714c2943e07b0f21e0340670cc1902f05c0b41642c0570ac1541b0330640c41802e05a0881001e03a0700d819)]
theorem table63_0 : correct roots z63.1 d63_0 k63_0 = true := by decide +kernel
theorem single63_0 : fast roots z63.1 z63.2 d63_0 k63_0 1 = true := by decide +kernel
def q63_0 := quick z63.1 z63.2 d63_0 k63_0 2
theorem step63_0_0 : (pairRows.take 40).all q63_0 = true := by decide +kernel
theorem step63_0_1 : ((pairRows.drop 40).take 40).all q63_0 = true := by decide +kernel
theorem step63_0_2 : (((pairRows.drop 40).drop 40).take 40).all q63_0 = true := by decide +kernel
theorem step63_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q63_0 = true := by decide +kernel
theorem double63_0 : fast roots z63.1 z63.2 d63_0 k63_0 2 = true := by
  change pairRows.all q63_0 = true
  apply joinRows 40 step63_0_0
  apply joinRows 40 step63_0_1
  apply joinRows 40 step63_0_2
  exact step63_0_3
theorem checked63_0 : check roots z63.1 z63.2 d63_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table63_0 single63_0 double63_0
theorem pass63 : certify roots z63.1 z63.2 d63_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked63_0,Bool.and_self]
  · decide +kernel
theorem ready63 : ready (base roots) (OddTwo.Small.colour z63.1) z63.2 := word lab tri pass63
def batch : Palette := [z60, z61, z62, z63]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready60
  · exact ready61
  · exact ready62
  · exact ready63
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B60
