module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B72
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

def z72 : ℕ × Shade := ((recBits% 11 0xe42c8108a10c2082502e02c04604a0940a804428810720d2864c08490620a410608c01442844988810c210308520a21402302a04e0640c015), 3)
def d72_0 : Data := ⟨![[(4, 6), (8, 2), (1, 5), (5, 4), (7, 1)], [(2, 5), (1, 7), (8, 6), (7, 2), (0, 1)], [(8, 1), (3, 5), (6, 6), (7, 8), (0, 0)], [(5, 2), (4, 1), (3, 0), (6, 5), (2, 6)]], ![[[34], [24, 34]], [[5], [5, 258], [5, 264]], [[9]], [[24], [40], [40, 80]]]⟩
def k72_0 : Cache := ![(recBits% 11 0x1a594ae95528a3145a8a50ea1b42a84d08a0f415e13c1780c8990b20556aa954aa852ea594aa9432864cc919129c534a514929051ca31451e83c8788cc1943245c0b616a2d0558aa1522985287c0f61e8340670cc1942f05d0b61642b85606c0cc190310600bc1702d0440840f81e03a0700d819),(recBits% 11 0x1a594ae94518a2f4568750da1542283505788f09e0bc0648c89902ac554aa55429852ca54ca193324644c814e298528a414728a3d0798f21e23c0660cb1923205c0b716c2d4568ac1542a0538a60f81e83c8780d019c3305e0ba1702d0580ae1582a83606a0d01903005e0b8168220420800d81a),(recBits% 11 0x34b295d2aa3145e8b515a1d43285d08a0f419e23c1780c9191321640ab1552a852ca554a194322640a714d296528a414628a3d0798f21e23c0660cb1902e05b0b51682b8568ac1562a0538a50f81ec3d0780d019c330650c81742e05b0b41602b8560aa0d81a8340640bc168220420800f81e03806c0d019),(recBits% 11 0x1a594ae94d28a2f45a8ad14a1d4368650ba1542684507a0d415e23c2782f0192323644c85562ab552aa14ba95528650c919029c530a594928e518a28f41e63c8658c916e2d85a8ae15a2b0548a714c1f03d8670cc1902f05d0b41642c0570aa0d81a8330640c41802e05a0841001f03c0700d81a)]
theorem table72_0 : correct roots z72.1 d72_0 k72_0 = true := by decide +kernel
theorem single72_0 : fast roots z72.1 z72.2 d72_0 k72_0 1 = true := by decide +kernel
def q72_0 := quick z72.1 z72.2 d72_0 k72_0 2
theorem step72_0_0 : (pairRows.take 40).all q72_0 = true := by decide +kernel
theorem step72_0_1 : ((pairRows.drop 40).take 40).all q72_0 = true := by decide +kernel
theorem step72_0_2 : (((pairRows.drop 40).drop 40).take 40).all q72_0 = true := by decide +kernel
theorem step72_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q72_0 = true := by decide +kernel
theorem double72_0 : fast roots z72.1 z72.2 d72_0 k72_0 2 = true := by
  change pairRows.all q72_0 = true
  apply joinRows 40 step72_0_0
  apply joinRows 40 step72_0_1
  apply joinRows 40 step72_0_2
  exact step72_0_3
theorem checked72_0 : check roots z72.1 z72.2 d72_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table72_0 single72_0 double72_0
theorem pass72 : certify roots z72.1 z72.2 d72_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked72_0,Bool.and_self]
  · decide +kernel
theorem ready72 : ready (base roots) (OddTwo.Small.colour z72.1) z72.2 := word lab tri pass72
def z73 : ℕ × Shade := ((recBits% 11 0x721640b0560611c1182101180b0044284d0720d418508a094026442c8310418028450092120224438510941142202804c0940d019), 6)
def d73_0 : Data := ⟨![[(1, 3), (0, 2), (6, 1), (7, 4), (2, 7)], [(3, 5), (8, 2), (5, 7), (4, 8), (0, 4)], [(7, 1), (5, 4), (1, 5), (8, 7), (6, 2)], [(6, 0), (2, 1), (3, 7), (8, 4)]], ![[[192], [5, 192], [20, 192]], [[33], [264], [33, 136]], [[34], [34, 257]], [[5], [10], [24], [80], [257], [258], [260], [264], [5, 264], [24, 257], [24, 260], [80, 257], [80, 260]]]⟩
def d73_1 : Data := ⟨![[(7, 4), (6, 1), (1, 5), (0, 2), (8, 7)], [(7, 1), (2, 7), (3, 5), (6, 2), (8, 4)], [(1, 3), (5, 7), (0, 4), (2, 1), (6, 0)], [(8, 2), (3, 7), (4, 8), (5, 4)]], ![[[65], [257], [18, 257]], [[136], [136, 260]], [[5], [5, 34], [5, 40]], [[18], [20], [24], [33], [34], [40], [48], [80], [136], [264], [18, 136], [18, 264], [20, 40], [24, 34], [33, 136], [34, 80], [34, 264], [36, 264], [48, 136], [48, 264], [160, 264]]]⟩
def k73_0 : Cache := ![(recBits% 11 0x69652ba554a694517a2d4568750da1942e84d08a0af11e0b24644c85902ac554aa14b29552864cc899029c534a59492905147a0f31e23c0660cb1943245b8b616a2d0570ad1582a4540a714a1f03d87a0f21e0338660c81782e05b0b21602b83606a0cc1883005e0b41082003e0700d819),(recBits% 11 0xd2ca554628bd16a2943a86d0ca1542283d05788f0de13c1780c9191b21640ab155aaa530a594aa94328644c814e29852ca514828e5187a0f11e0330658c91702dc5a8ae15a2a8530a50f81e83c8680cc1902e05b0b415c2b05506c0d41a0330600bc170220420800f81e03806c0d019),(recBits% 11 0x69652aa534a28c516a2b4528750ba1542683d06786f09e0b24646c8955aaa552a614ba9652a648c899029a52ca514828c5147a0f31e4330658ca1902e05b8b415a2a8548a814e2943e07b0f41e43c0670cc1943205e0ba1682c8580ae1582a83606a0cc1883005e0b81682204207c0f01d03806c0d019),(recBits% 11 0x34a694516a2943285d07a0af0de13c1646c8990aab552aa14ba9652864cc894d29852ca414728c3cc790f0196324640b716c2d0568ac1562a8540a714c2943d8790ce1983205c0b61682c0570ac1541a8320600b8168210400780e01b)]
theorem table73_0 : correct roots z73.1 d73_0 k73_0 = true := by decide +kernel
theorem single73_0 : fast roots z73.1 z73.2 d73_0 k73_0 1 = true := by decide +kernel
def q73_0 := quick z73.1 z73.2 d73_0 k73_0 2
theorem step73_0_0 : (pairRows.take 40).all q73_0 = true := by decide +kernel
theorem step73_0_1 : ((pairRows.drop 40).take 40).all q73_0 = true := by decide +kernel
theorem step73_0_2 : (((pairRows.drop 40).drop 40).take 40).all q73_0 = true := by decide +kernel
theorem step73_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q73_0 = true := by decide +kernel
theorem double73_0 : fast roots z73.1 z73.2 d73_0 k73_0 2 = true := by
  change pairRows.all q73_0 = true
  apply joinRows 40 step73_0_0
  apply joinRows 40 step73_0_1
  apply joinRows 40 step73_0_2
  exact step73_0_3
theorem checked73_0 : check roots z73.1 z73.2 d73_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table73_0 single73_0 double73_0
def k73_1 : Cache := ![(recBits% 11 0x695d2aa534a28bd16a2b45286d0ba1541e82bc4786f0992323644c85562aa552a614ba9652a64cc919029c534a514928a3d0798f21e0330658ca1923205c0b716a2d0570ab1542a4538a614a1f03d87a0f21e0340660ca1902f05d0b61642b8560aa0d81a8320620bc1702d0440840f81e03a06c0d019),(recBits% 11 0x695d29a5145e8b514a1b43285d0aa1141e833c4784f0592323644c85562a9530a5d4b194324640a714c296528a494628a3d0798f21e2330658c91902e05b8b415c2b0558aa1522a0538a614a1f03d8790f01a0330640ba1702d85a0b21602b8560aa0d81a8330620c01702d0440841001e03a0700d819),(recBits% 11 0x34b295d2aa534a28c516a2b4368650ba1341a82bc3784f0591b22640ab155aaa552aa14c29652aa50c9992320534a614b290518a28f41e43c0660cb1942e05b0b415c2b4560a91502943d87a0f21e0340660ca1902f05d0b61642c05606c0d0198310600b81682204007c0d019),(recBits% 11 0xd2ba2f45a8ad0da1942e84507a0cf0de13c1780c8990b20556aa94ba9552864cc814d296528a414728c514788f01943205b0b51682b0558a614a1ec3c0670ca16c2d0580ac1541a8340640c01782d0420800f81e03806c0d019)]
theorem table73_1 : correct roots z73.1 d73_1 k73_1 = true := by decide +kernel
theorem single73_1 : fast roots z73.1 z73.2 d73_1 k73_1 1 = true := by decide +kernel
def q73_1 := quick z73.1 z73.2 d73_1 k73_1 2
theorem step73_1_0 : (pairRows.take 40).all q73_1 = true := by decide +kernel
theorem step73_1_1 : ((pairRows.drop 40).take 40).all q73_1 = true := by decide +kernel
theorem step73_1_2 : (((pairRows.drop 40).drop 40).take 40).all q73_1 = true := by decide +kernel
theorem step73_1_3 : (((pairRows.drop 40).drop 40).drop 40).all q73_1 = true := by decide +kernel
theorem double73_1 : fast roots z73.1 z73.2 d73_1 k73_1 2 = true := by
  change pairRows.all q73_1 = true
  apply joinRows 40 step73_1_0
  apply joinRows 40 step73_1_1
  apply joinRows 40 step73_1_2
  exact step73_1_3
theorem checked73_1 : check roots z73.1 z73.2 d73_1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table73_1 single73_1 double73_1
theorem pass73 : certify roots z73.1 z73.2 d73_0 [d73_1] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked73_0,checked73_1,Bool.and_self]
  · decide +kernel
theorem ready73 : ready (base roots) (OddTwo.Small.colour z73.1) z73.2 := word lab tri pass73
def batch : Palette := [z72, z73]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact ready72
  · exact ready73
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B72
