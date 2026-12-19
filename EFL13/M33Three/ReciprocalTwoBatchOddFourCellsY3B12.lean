module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B12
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

def z12 : ℕ × Shade := ((recBits% 11 0x390ac158084104a08c1081701a02b0050688910a20424840a11412804c89890920e30048890114218428840c214c2504908a1101482804c0900c015), 1)
def d12_0 : Data := ⟨![[(0, 4), (1, 5), (7, 2), (8, 0), (3, 8)], [(8, 2), (6, 4), (7, 3), (5, 6), (2, 0)], [(1, 7), (4, 5), (6, 0), (8, 3), (2, 4)], [(3, 4), (7, 6), (6, 3), (4, 0), (5, 2)]], ![[[9], [258], [5, 258]], [[36], [36, 66]], [[80], [260], [36, 80]], [[24], [40]]]⟩
def k12_0 : Cache := ![(recBits% 11 0x34aa94d28a3145a8ad14a1942a84d07a0cf11e1bc1780c8d90b20556aa55429852ea50ca193324644c814e29a528a414728c3d0798f21e23c0650c91902e05b8b616a2d0570ad1582a4540a714c1ec3c8780ce198328640bc1742e05a0b21602b85606a0d01903005e0881082003c0740e01a),(recBits% 11 0x69652ba554a68bd16a2b43a86d0ca1742683d06788f0de0324642c81562ab552aa14ba95528650c9992320538a694c292520a39451e83c8788f0194324640b51682b8560aa15229c530a50f81ec3d0790ce198328640bc1702d85a0b21602b05506c0d4198320620c01782e05a0841001f03c0700d81a),(recBits% 11 0x34b295529a5145a8ad0ea1942e84d07a0d415e23c3782f0192323644c85902ac556aa954a9752ca50ca19329c534a5949290518a28f41e63c8780cc196324640b616a2d0568ac1562a4540a714c1f03d87a0f019c330640bc1742e0590ae1541b0340660c41802f05a0841001f03806c0d019),(recBits% 11 0x1a594ae95529a3145e8b515a2943a86d0ca1742a84d08a0f415e23c3780c8d91320558aad5529852ea594a194322640a694b294524a414628a3c8788f01943245b8b51682b4560ab15029c530a50f41e4340660ca1902f05c0b41642b05506c0d4198310600bc170220420800f81e03806c0d019)]
theorem table12_0 : correct roots z12.1 d12_0 k12_0 = true := by decide +kernel
theorem single12_0 : fast roots z12.1 z12.2 d12_0 k12_0 1 = true := by decide +kernel
def q12_0 := quick z12.1 z12.2 d12_0 k12_0 2
theorem step12_0_0 : (pairRows.take 40).all q12_0 = true := by decide +kernel
theorem step12_0_1 : ((pairRows.drop 40).take 40).all q12_0 = true := by decide +kernel
theorem step12_0_2 : (((pairRows.drop 40).drop 40).take 40).all q12_0 = true := by decide +kernel
theorem step12_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q12_0 = true := by decide +kernel
theorem double12_0 : fast roots z12.1 z12.2 d12_0 k12_0 2 = true := by
  change pairRows.all q12_0 = true
  apply joinRows 40 step12_0_0
  apply joinRows 40 step12_0_1
  apply joinRows 40 step12_0_2
  exact step12_0_3
theorem checked12_0 : check roots z12.1 z12.2 d12_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table12_0 single12_0 double12_0
theorem pass12 : certify roots z12.1 z12.2 d12_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked12_0,Bool.and_self]
  · decide +kernel
theorem ready12 : ready (base roots) (OddTwo.Small.colour z12.1) z12.2 := word lab tri pass12
def z13 : ℕ × Shade := ((recBits% 11 0x1c85902c04238230420540980d01602301600a051122144084d07143212418828c11802884909112022c300520a21282484808a0a4140260480680c014), 3)
def d13_0 : Data := ⟨![[(7, 6), (5, 5), (8, 0), (6, 4), (1, 1)], [(0, 8), (6, 5), (2, 2), (4, 0), (8, 4)], [(1, 0), (2, 4), (5, 6), (7, 1), (3, 2)], [(7, 0), (4, 4), (6, 7), (3, 6), (8, 2)]], ![[[258], [40, 258]], [[17], [80]], [[40], [160], [6, 160]], [[136], [17, 136]]]⟩
def k13_0 : Cache := ![(recBits% 11 0x34b295d29a514628bd15a2943685d09a1141a82bc4784f0592323644ab155aaa552a614ba9652a650c9191320530a594a29251ca30f41e63c8780cc1943205c0b716c2d0568ac1542a4540a50f61e83c8780d019c330650ba1702d85a0b21602b8560aa0d41a0330640c41802f05a0841001e03806c0d019),(recBits% 11 0x34ae95529a2f4568a50da1942e85508a0f419e23c3784f0192323642c81562ab554aa55429852ea54ca19229c534a514929051c7a0f21e23c0658ca1923205c0b716a2d0570ad1582ac548a714c1f03d0790f01a0328640bc1702d85a0b21581b0350680cc190310600bc1102103c0740e01a),(recBits% 11 0x695d2aa534a28c517a2d4528750da1742684507a0d415e23c2782f0190b20554aa55429852ca50ca193324644c814d29852ca494828c5147a0f31e23c0658c81702dc5a0ae15a2ac548a814c1e83c8780d019c3205e0ba1702d8580ae1582a8350680cc1802f05c0b4110210400740d819),(recBits% 11 0x1a554a694517a2d4568a50ca1742a84506a0af11e1bc1646c8990aac552a614ba9652a650c999029a52ca514928c5147a0f31e43c0660ca1902e05b8b51682b8568ac1562a8548a814e2983e07a0f01a0330640bc1742d0580ae1541b0340660c81882f05c0b41102104007c0f01d03806c0d019)]
theorem table13_0 : correct roots z13.1 d13_0 k13_0 = true := by decide +kernel
theorem single13_0 : fast roots z13.1 z13.2 d13_0 k13_0 1 = true := by decide +kernel
def q13_0 := quick z13.1 z13.2 d13_0 k13_0 2
theorem step13_0_0 : (pairRows.take 40).all q13_0 = true := by decide +kernel
theorem step13_0_1 : ((pairRows.drop 40).take 40).all q13_0 = true := by decide +kernel
theorem step13_0_2 : (((pairRows.drop 40).drop 40).take 40).all q13_0 = true := by decide +kernel
theorem step13_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q13_0 = true := by decide +kernel
theorem double13_0 : fast roots z13.1 z13.2 d13_0 k13_0 2 = true := by
  change pairRows.all q13_0 = true
  apply joinRows 40 step13_0_0
  apply joinRows 40 step13_0_1
  apply joinRows 40 step13_0_2
  exact step13_0_3
theorem checked13_0 : check roots z13.1 z13.2 d13_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table13_0 single13_0 double13_0
theorem pass13 : certify roots z13.1 z13.2 d13_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked13_0,Bool.and_self]
  · decide +kernel
theorem ready13 : ready (base roots) (OddTwo.Small.colour z13.1) z13.2 := word lab tri pass13
def z14 : ℕ × Shade := ((recBits% 11 0xe42c83606c04228430820840a80ac098028044684908a1041a830a013120e30c4908a110218428840c41482804a0921201402604806c0b015), 1)
def d14_0 : Data := ⟨![[(2, 0), (7, 2), (8, 8), (5, 6), (6, 7)], [(6, 4), (3, 6), (2, 3), (4, 2), (8, 5)], [(8, 0), (1, 2), (4, 3), (7, 4), (6, 6)], [(0, 4), (3, 3), (7, 0), (5, 2), (1, 6)]], ![[[132], [48, 132]], [[20], [24]], [[66], [258], [24, 66]], [[40], [5, 40], [40, 258]]]⟩
def k14_0 : Cache := ![(recBits% 11 0x34ae94d28a3145e8ad0ea1b42e85509a11415e1bc2780c9191320558aad5429752c64cc9191320534a614b290518a28f41e23c0660ca1922e05b0b515c2b0558aa14e2985287c0f61e83c8780d019c330650ba1702d85a0b21602b85606c0d41a0330640c41802f05c0b41102103e0740d81a),(recBits% 11 0xd2ba554a28bd15a294368650ba0f41a82bc3784f0592323644c85902ac556aa95429852ea554a194324644a714d29852ca494828e5187a0f21e23c0660cb1943205c0b716a2b4560ab1542a4540a714c2943e07a0ca1902f05c0b61682c8570ac1541b0350680c81802f05a0881081f03c0740e019),(recBits% 11 0x1a594ae95529a3145e8b515a1d43284d08a0ef09e0bc0648c8990b20558aa954aa8530a594aa94326644c814d298520a394628a3d0798f11e0330658ca1922e05b0b51682b8568ac1542a4540a714c2943e0790f01a0338650c81782e85a0b21602b03606a0d0190310600bc1702d0440841001e03806c0d019),(recBits% 11 0x1a594ae95528a3145e8b515a294368650ba1341e833c4786f05e0324642c81562ab550a614ba95528650c9992322640a694b294524a414728c3d0790f11e0330640b816c2d4560ab1542a4538a60f81ec3d0680ce198328640ba1702d85a0b21602b0350680c81883005e0841001f03c0700d81a)]
theorem table14_0 : correct roots z14.1 d14_0 k14_0 = true := by decide +kernel
theorem single14_0 : fast roots z14.1 z14.2 d14_0 k14_0 1 = true := by decide +kernel
def q14_0 := quick z14.1 z14.2 d14_0 k14_0 2
theorem step14_0_0 : (pairRows.take 40).all q14_0 = true := by decide +kernel
theorem step14_0_1 : ((pairRows.drop 40).take 40).all q14_0 = true := by decide +kernel
theorem step14_0_2 : (((pairRows.drop 40).drop 40).take 40).all q14_0 = true := by decide +kernel
theorem step14_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q14_0 = true := by decide +kernel
theorem double14_0 : fast roots z14.1 z14.2 d14_0 k14_0 2 = true := by
  change pairRows.all q14_0 = true
  apply joinRows 40 step14_0_0
  apply joinRows 40 step14_0_1
  apply joinRows 40 step14_0_2
  exact step14_0_3
theorem checked14_0 : check roots z14.1 z14.2 d14_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table14_0 single14_0 double14_0
theorem pass14 : certify roots z14.1 z14.2 d14_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked14_0,Bool.and_self]
  · decide +kernel
theorem ready14 : ready (base roots) (OddTwo.Small.colour z14.1) z14.2 := word lab tri pass14
def z15 : ℕ × Shade := ((recBits% 11 0x6c0c2284104a0540981101181301600a0940223424845071432624c0851081802884909112022c428840c4184300520a01282484504c0940c017), 5)
def d15_0 : Data := ⟨![[(5, 6), (1, 3), (2, 2), (6, 4), (0, 7)], [(1, 2), (3, 1), (8, 6), (4, 4), (7, 3)], [(2, 0), (8, 8), (4, 3), (6, 1), (7, 2)], [(3, 2), (5, 0), (7, 1), (6, 6), (8, 3)]], ![[[33], [36], [33, 260]], [[18], [18, 136]], [[80], [80, 132]], []]⟩
def k15_0 : Cache := ![(recBits% 11 0xd2ca574aa94d28a314568a50da1942a84507a0d415e13c1780c9191b22642ab155aaa552aa14c29752a650c9191320538a614a28e518a28f41e63c8788cc1943245b8b515c2b4560a814e1ec3d0790f01a0338650c81782e85c0b01582a83606a0d01903005e0b81102103c0700d019),(recBits% 11 0x1a594ae94518a2b4528750da1742684505786f09e0bc0646c8990b20556aa95429752aa50ca192322640a714d29852ca494828e518a28f41e43c0660ca1902e05b8b616a2d0570ad1582ac540a714c2943e07a0f01a0330650c81782d8590ae1581b0350680c41802d0440841001d03806c0d019),(recBits% 11 0xd2ca574aa94518a2f45a8750da1942a84d07a0af09e0bc0646c8990b20556aa95429752ca54ca19029c530a594a29251ca30f41e23c0660cb194324640b816e2d85a8ae15a2b0550a91502985287c0f61e43c0680ce1942f05d0b61682c0560aa0d81a8340660c41802f05c0b41102003e0740e01b),(recBits% 11 0x695d2aa5345e8b515a294368650ba1542283505788f05e0324646c81562ab552a614aa94328648c899029c530a594a29251ca28f41e63c0660cb1942e05b8b61682b8568ac1542a0538a50f81ec3d0790d019c330650c81782e05b0b41642c0570ac0d81a8340620bc1702204207c0f01d03806c0d019)]
theorem table15_0 : correct roots z15.1 d15_0 k15_0 = true := by decide +kernel
theorem single15_0 : fast roots z15.1 z15.2 d15_0 k15_0 1 = true := by decide +kernel
def q15_0 := quick z15.1 z15.2 d15_0 k15_0 2
theorem step15_0_0 : (pairRows.take 40).all q15_0 = true := by decide +kernel
theorem step15_0_1 : ((pairRows.drop 40).take 40).all q15_0 = true := by decide +kernel
theorem step15_0_2 : (((pairRows.drop 40).drop 40).take 40).all q15_0 = true := by decide +kernel
theorem step15_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q15_0 = true := by decide +kernel
theorem double15_0 : fast roots z15.1 z15.2 d15_0 k15_0 2 = true := by
  change pairRows.all q15_0 = true
  apply joinRows 40 step15_0_0
  apply joinRows 40 step15_0_1
  apply joinRows 40 step15_0_2
  exact step15_0_3
theorem checked15_0 : check roots z15.1 z15.2 d15_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table15_0 single15_0 double15_0
theorem pass15 : certify roots z15.1 z15.2 d15_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked15_0,Bool.and_self]
  · decide +kernel
theorem ready15 : ready (base roots) (OddTwo.Small.colour z15.1) z15.2 := word lab tri pass15
def batch : Palette := [z12, z13, z14, z15]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready12
  · exact ready13
  · exact ready14
  · exact ready15
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B12
