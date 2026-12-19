module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B24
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

def z24 : ℕ × Shade := ((recBits% 11 0xe42c836021142184102e02c04504a0540223424839061422825009893021441c61892120224430620a21101502904a0600b015), 0)
def d24_0 : Data := ⟨![[(8, 2), (7, 1), (6, 5), (4, 3), (5, 6)], [(0, 7), (2, 8), (7, 2), (1, 3), (4, 5)], [(1, 7), (5, 3), (6, 2), (3, 1), (8, 5)], [(6, 6), (8, 4), (2, 7), (7, 3), (3, 5)]], ![[], [[20], [20, 257]], [[34], [264], [34, 264]], [[132], [264], [10, 132]]]⟩
def k24_0 : Cache := ![(recBits% 11 0x34b295d2aa534628bd16a2b43a86d0ca1742683d06788f0de0323644c81562ab554aa14c29752ca50ca191320538a694b294524a414628a3c8788f0196328648c816e2d45a0ad1582ac540a714c2943e07a0f21e0340660ca1782e05b0b41642b85506a0d0198320620c01782e0440841001e03806c0d019),(recBits% 11 0x1a594ae95529a3145e8b514a1d43285509a0f419e23c3782f0192323642ab155aa8530a5d4a193324644a714c296528a494828e3cc790f019832c650c91902dc5b0b415c2ac550a915029c5307b0f41e43c0670c81702d85a0b015c2b0360680cc190310600b81102003c0740e01b),(recBits% 11 0x1a554a68bd16a2b45286d0ca1742283d05788f0de0bc0648c8d912ac554aa55429852ea594aa9432864cc894e29a52ca494828c5147a0f31e43c0660ca1902dc5b0b415c2b4548a814e2943e07a0f21e0340670ca1902f05d0b816c2c8570ac1541b0340660c41702d0440800f81d03806c0d019),(recBits% 11 0xd2ba514628bd14a1d4368650aa1341e82bc4784f0592321640aa954aa8530a50ca193322538a694c292520a39461e83cc790f11e032c650c91902dc5a8b415c2b4560ab1542a4540a714a1ec3d0780d019c328640bc1742e05b0b41642c0570ac1541a8340660c01782e05a0881081f03c0740e01a)]
theorem table24_0 : correct roots z24.1 d24_0 k24_0 = true := by decide +kernel
theorem single24_0 : fast roots z24.1 z24.2 d24_0 k24_0 1 = true := by decide +kernel
def q24_0 := quick z24.1 z24.2 d24_0 k24_0 2
theorem step24_0_0 : (pairRows.take 40).all q24_0 = true := by decide +kernel
theorem step24_0_1 : ((pairRows.drop 40).take 40).all q24_0 = true := by decide +kernel
theorem step24_0_2 : (((pairRows.drop 40).drop 40).take 40).all q24_0 = true := by decide +kernel
theorem step24_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q24_0 = true := by decide +kernel
theorem double24_0 : fast roots z24.1 z24.2 d24_0 k24_0 2 = true := by
  change pairRows.all q24_0 = true
  apply joinRows 40 step24_0_0
  apply joinRows 40 step24_0_1
  apply joinRows 40 step24_0_2
  exact step24_0_3
theorem checked24_0 : check roots z24.1 z24.2 d24_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table24_0 single24_0 double24_0
theorem pass24 : certify roots z24.1 z24.2 d24_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked24_0,Bool.and_self]
  · decide +kernel
theorem ready24 : ready (base roots) (OddTwo.Small.colour z24.1) z24.2 := word lab tri pass24
def z25 : ℕ × Shade := ((recBits% 11 0xe41c8160ac0d8084704a08c0a810a0d1121041c834a1932260428829041822444808810c1883084a092120230440520900d815), 0)
def d25_0 : Data := ⟨![[(2, 7), (8, 4), (7, 5), (4, 1), (6, 2)], [(2, 4), (0, 8), (8, 1), (1, 3), (7, 7)], [(5, 6), (3, 7), (6, 1), (4, 4), (8, 2)], [(7, 2), (5, 5), (3, 3), (6, 6), (0, 7)]], ![[[132], [66, 132]], [[6], [132], [65, 132]], [[24], [48], [9, 48]], [[65], [48, 65], [65, 160]]]⟩
def k25_0 : Cache := ![(recBits% 11 0x1a594ae95528a3145e8b50ea1b42a84d08a0f415e1bc1780c9191b21640ab155aa8530a54c9191320534a614a29051ca31451e43c4780cc196328648c81702dc5b0b515c2b0558aa1522a0538a50f81e83c8780d01983285e0b816c2c8560aa0d41a0330640c41782e05a0881082003e0700d81a),(recBits% 11 0xd2ca574a28c517a2b43a85d0aa1342282bc3784f05e0323644c8155aaa552a5d4a994326648c814e29852ca494728a3d0798f21e23c0660cb194324640b816c2d4570ab1542a4540a70f81ec3d0790f01a0338660ca1702d85a0b21602b85506c0d0198320620c0168220400740e01b),(recBits% 11 0x695d2aa5145e8b515a1b43285d0aa1141e83505788f0de0bc0648c8d91321558aa95429852ea554a194322640a714b294524a414628a3c8788cc1963285c0b716c2d4570ad1562a4538a60f81e8340660ca1902f05c0b41642b8560aa0d41a0320620c0168220420800f81e03806c0d019),(recBits% 11 0x1a594ae94d28a3145a8ad14a1d4368650aa1141e83505788f09e0b24646c89562ab552a614ba9652a650c9191320538a614b294518a28f41e63c8660cb1902e05b8b415c2b4560aa15029c5287c0f21e0340670cc1943205d0b816c2d0580ae1541b0350660c01702d0440841001f03c0700d81a)]
theorem table25_0 : correct roots z25.1 d25_0 k25_0 = true := by decide +kernel
theorem single25_0 : fast roots z25.1 z25.2 d25_0 k25_0 1 = true := by decide +kernel
def q25_0 := quick z25.1 z25.2 d25_0 k25_0 2
theorem step25_0_0 : (pairRows.take 40).all q25_0 = true := by decide +kernel
theorem step25_0_1 : ((pairRows.drop 40).take 40).all q25_0 = true := by decide +kernel
theorem step25_0_2 : (((pairRows.drop 40).drop 40).take 40).all q25_0 = true := by decide +kernel
theorem step25_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q25_0 = true := by decide +kernel
theorem double25_0 : fast roots z25.1 z25.2 d25_0 k25_0 2 = true := by
  change pairRows.all q25_0 = true
  apply joinRows 40 step25_0_0
  apply joinRows 40 step25_0_1
  apply joinRows 40 step25_0_2
  exact step25_0_3
theorem checked25_0 : check roots z25.1 z25.2 d25_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table25_0 single25_0 double25_0
theorem pass25 : certify roots z25.1 z25.2 d25_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked25_0,Bool.and_self]
  · decide +kernel
theorem ready25 : ready (base roots) (OddTwo.Small.colour z25.1) z25.2 := word lab tri pass25
def z26 : ℕ × Shade := ((recBits% 11 0xe42c83902c158084104e03405604a0d09211418508a093126042c828c21442844888a1122203184908a110150260480680c016), 0)
def d26_0 : Data := ⟨![[(5, 3), (3, 7), (8, 2), (4, 1), (7, 5)], [(8, 4), (7, 2), (0, 7), (2, 1), (1, 3)], [(5, 1), (1, 6), (3, 2), (6, 7), (7, 3)], [(2, 7), (4, 5), (8, 3), (6, 1), (0, 8)]], ![[[264], [160, 264]], [[5], [5, 18]], [[34], [40], [40, 192]], [[17], [260], [80, 260]]]⟩
def k26_0 : Cache := ![(recBits% 11 0x696528a3145e8ad14a1d43685d0aa1342283505786f09e0bc0646c8990aab554aa14ba9652aa50ca192322640a714d29852ca5149290518a28f41e43c4660cb1942e05b8b515c2b4560a915029c5307c0f41e0340660ca1902f05b0b41642b85606c0d41a0320600bc1682104007c0f01d03806c0d019),(recBits% 11 0x1a594aa94d18a2d45686d0ca1742684506788f0de1324646c89902ac556aa95429852ca50ca193324644c814d29852ca51492905147a0f31e43c4660cb194324640b816c2d0568ab1542a4540a614a1f03d87a0f21e0340660ca1902e85c0b41602b05506a0d0198310600b81682003e0780e81a),(recBits% 11 0x1a594ae94d18a2f45a8ad14a1d4368650aa1342283d05784f05e0323644c8555aa9550a5d4b294328648c814e298528a494628a3d0798f21e2330658b816e2d4570ac1522a0538a60f81ec3c8780d019c330650c81782e85a0b015c2b05506c0d4190310600b8168220420800f01d03806c0d019),(recBits% 11 0xd2ca534a28bd15a1d43685d0aa1141a82bc4784f05e0323644c85902ac556aa954aa8530a5d4b295328648c814c296528a394628a3d0798f21e0330658ca1923205c0b716c2d4570ad1582ac540a714c2943d87a0f01a0338660bc1742e05a0b01541b0350680cc1903005e0b4110210400700d81a)]
theorem table26_0 : correct roots z26.1 d26_0 k26_0 = true := by decide +kernel
theorem single26_0 : fast roots z26.1 z26.2 d26_0 k26_0 1 = true := by decide +kernel
def q26_0 := quick z26.1 z26.2 d26_0 k26_0 2
theorem step26_0_0 : (pairRows.take 40).all q26_0 = true := by decide +kernel
theorem step26_0_1 : ((pairRows.drop 40).take 40).all q26_0 = true := by decide +kernel
theorem step26_0_2 : (((pairRows.drop 40).drop 40).take 40).all q26_0 = true := by decide +kernel
theorem step26_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q26_0 = true := by decide +kernel
theorem double26_0 : fast roots z26.1 z26.2 d26_0 k26_0 2 = true := by
  change pairRows.all q26_0 = true
  apply joinRows 40 step26_0_0
  apply joinRows 40 step26_0_1
  apply joinRows 40 step26_0_2
  exact step26_0_3
theorem checked26_0 : check roots z26.1 z26.2 d26_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table26_0 single26_0 double26_0
theorem pass26 : certify roots z26.1 z26.2 d26_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked26_0,Bool.and_self]
  · decide +kernel
theorem ready26 : ready (base roots) (OddTwo.Small.colour z26.1) z26.2 := word lab tri pass26
def z27 : ℕ × Shade := ((recBits% 11 0xe42b05606c04208250420540980ec0d412814448851021041a508a090820a410600a1122240430840c6148288500921201502804c06c0b015), 1)
def d27_0 : Data := ⟨![[(2, 2), (1, 4), (7, 3), (6, 5), (0, 7)], [(6, 4), (8, 2), (4, 5), (3, 6), (7, 0)], [(5, 8), (6, 2), (8, 3), (2, 4), (1, 7)], [(3, 3), (7, 5), (8, 0), (5, 4), (4, 2)]], ![[[65], [6, 65]], [[80]], [[6], [36], [6, 65]], [[40], [40, 260]]]⟩
def k27_0 : Cache := ![(recBits% 11 0x1a594ae95529a514628b515a1d4368650aa1141e83505788f05e0324646c85902ab552aa14c29752a650c9191320538a614a28c5147a0f31e43c4780cc196328648b816e2d4570ad1582a8538a614a1f03d87a0f21e0338660ca1782e85a0b015c2b05506c0d01903005e0b4110210400700d81a),(recBits% 11 0xd2ca554a28c517a2943a8650aa1342283d05786f09e0b22642c81552a9550a5d4b295528650c894e29a530a594929051ca30f41e63c4780cc1943205c0b716c2d45a0ad1582ac550a91502985287c0f21e0340670ca1902f05d0b61682c0560aa0d8198320620bc170220420800f81e03a06c0d019),(recBits% 11 0x34b295d29a514628ad14a1b42e85509a11419e23c3784c9191b22642aad552a9550a614b295528650c9992320534a614a292520a28f41e63c8788cc1963285c0b515a2b0558a915029c5307c0f61e83c8660ca1902e85b0b41642c0570ac1541a8340660c81882f05c0b41001f03a06c0d019),(recBits% 11 0x1a594ae94d18a2f4528750da1742a84d08a0d415e23c3784f0192322640ab155aaa530a5d4b294326648c899029c534a614b294524a414728c3c8788f01943245c0b616a2b8558aa15229c5287b0f41e4338660ca1902e85c0b61602b05506c0d41a03105e0b81102104007c0f01d03806c0d019)]
theorem table27_0 : correct roots z27.1 d27_0 k27_0 = true := by decide +kernel
theorem single27_0 : fast roots z27.1 z27.2 d27_0 k27_0 1 = true := by decide +kernel
def q27_0 := quick z27.1 z27.2 d27_0 k27_0 2
theorem step27_0_0 : (pairRows.take 40).all q27_0 = true := by decide +kernel
theorem step27_0_1 : ((pairRows.drop 40).take 40).all q27_0 = true := by decide +kernel
theorem step27_0_2 : (((pairRows.drop 40).drop 40).take 40).all q27_0 = true := by decide +kernel
theorem step27_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q27_0 = true := by decide +kernel
theorem double27_0 : fast roots z27.1 z27.2 d27_0 k27_0 2 = true := by
  change pairRows.all q27_0 = true
  apply joinRows 40 step27_0_0
  apply joinRows 40 step27_0_1
  apply joinRows 40 step27_0_2
  exact step27_0_3
theorem checked27_0 : check roots z27.1 z27.2 d27_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table27_0 single27_0 double27_0
theorem pass27 : certify roots z27.1 z27.2 d27_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked27_0,Bool.and_self]
  · decide +kernel
theorem ready27 : ready (base roots) (OddTwo.Small.colour z27.1) z27.2 := word lab tri pass27
def batch : Palette := [z24, z25, z26, z27]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready24
  · exact ready25
  · exact ready26
  · exact ready27
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B24
