module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B28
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

def z28 : ℕ × Shade := ((recBits% 11 0xe4184104a0840a81302203405600a091122042484506a0c28450099131260428838c2182284500931142204308510818c290440540a40c015), 1)
def d28_0 : Data := ⟨![[(3, 2), (4, 3), (8, 4), (2, 0), (6, 6)], [(2, 3), (7, 8), (1, 2), (4, 7), (0, 5)], [(5, 2), (8, 8), (7, 0), (0, 4), (6, 3)], [(6, 2), (1, 8), (8, 3), (7, 7), (3, 4)]], ![[[20], [10, 20]], [[5], [5, 24]], [[65], [160], [65, 160]], [[66], [258]]]⟩
def k28_0 : Cache := ![(recBits% 11 0x34b295d29a314568a50ea1b42e85508a0d415e1bc2782f0192323642c81562ab554aa54b29552864cc919029a52ca514828e518a28f31e43c0660cb1942e05b0b51682b8568ac1562a8548a814e2985287c0f61e8340640bc1702d0590b015c2a8350680cc1882f05c0881001f03c0740d81a),(recBits% 11 0xd2ca574aa94d28a2f45a8ad0ea1742a84507a0d415e23c3784f0192323644c8155aaa550a614ba96324644c814e29a52ca514828e5147a0f21e23c0660cb1943245c0b716c2b4558aa14e2985287c0f41e0340660ca1782d85a0ae1582a83606a0cc1903005e0b81682204207c0e01a),(recBits% 11 0x69652ba554a28c517a2d4528750da1942a84d07a0af0de0bc0648c85562ab552aa14c29752aa50c9992322640a614b29451ca28f41e63c8788cb1943245c0b716c2b8568ac1562a4538a60f81ec3d0780d0198328640bc1742d85a0b215c2b05506c0d41a0330640c41702d0440841001f03c0740d81a),(recBits% 11 0x695d29a514628bd15a2943a85509a1141a82bc4784f0591321640aa954aa8530a594aa9432864cc919129a530a494828e3d0798f21e23c0658c91902e05b8b61682b8568ac1542a4538a614a1ec3d0780ce198328640bc1742e05a0b21602b8560aa0d41a0320600bc1702d0440841001e03a0700d81a)]
theorem table28_0 : correct roots z28.1 d28_0 k28_0 = true := by decide +kernel
theorem single28_0 : fast roots z28.1 z28.2 d28_0 k28_0 1 = true := by decide +kernel
def q28_0 := quick z28.1 z28.2 d28_0 k28_0 2
theorem step28_0_0 : (pairRows.take 40).all q28_0 = true := by decide +kernel
theorem step28_0_1 : ((pairRows.drop 40).take 40).all q28_0 = true := by decide +kernel
theorem step28_0_2 : (((pairRows.drop 40).drop 40).take 40).all q28_0 = true := by decide +kernel
theorem step28_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q28_0 = true := by decide +kernel
theorem double28_0 : fast roots z28.1 z28.2 d28_0 k28_0 2 = true := by
  change pairRows.all q28_0 = true
  apply joinRows 40 step28_0_0
  apply joinRows 40 step28_0_1
  apply joinRows 40 step28_0_2
  exact step28_0_3
theorem checked28_0 : check roots z28.1 z28.2 d28_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table28_0 single28_0 double28_0
theorem pass28 : certify roots z28.1 z28.2 d28_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked28_0,Bool.and_self]
  · decide +kernel
theorem ready28 : ready (base roots) (OddTwo.Small.colour z28.1) z28.2 := word lab tri pass28
def z29 : ℕ × Shade := ((recBits% 11 0x1b056021041182102603405808c0541a22420835061412804c89890a212420820c214428450091110184290510a012c2304504c0900d017), 1)
def d29_0 : Data := ⟨![[(3, 3), (6, 8), (5, 6), (4, 5), (8, 4)], [(0, 2), (2, 0), (5, 3), (7, 5), (1, 6)], [(1, 5), (8, 8), (7, 6), (0, 4), (6, 0)], [(6, 4), (7, 7), (8, 6), (2, 5), (3, 8)]], ![[[48], [80]], [[33], [36]], [], [[136], [136, 260]]]⟩
def k29_0 : Cache := ![(recBits% 11 0x1a574aa94d17a2d45686d0ca1742a84507a0d415e23c3784f0192323640aad552a9530a5d4b295528650c914e29a530a514929051ca28f11e0330658c91702dc5a8b415c2b4558aa1522a0530a50f81e83c8680cc1943205e0b81682c8560aa0d81a8340660c41782e0420800f81e03a0700d819),(recBits% 11 0x69652ba554a694518a2f45286d0ca1742684507a0cf11e13c1648c85902ac554aa55429852ca50ca193322640a694c296528a494828e5187a0f31e23c0660cb1923205c0b715a2ac550a91501f03d87a0f21a0338660c81742e05b0b41602b85606a0d01903105e0b81082003c0740e01b),(recBits% 11 0x69652ba554a28c517a2d4528750da1942683d05786f05e0324646c81562a9550a614ba9552864cc9191320534a614b28e518a28f41e43c4780cc196328648c81702dc5b0b51682b8568ac15629c530a50f81ec3d0790f01a0338660ca1902f05d0b81642b05506a0d01983105e0b81102003e0740d819),(recBits% 11 0x1a574a694518a2b4528750da1742a84d08a0af11e1bc2646c89902ab554a614b29432864cc919129c534a614929051ca30f41e63c8788cb1943205c0b616a2d0570ad1582ac550a915029c530a50f61e83c8780d01983205d0b816c2d0590b01582a8350680cc1902f05c0b41102003e06c0d019)]
theorem table29_0 : correct roots z29.1 d29_0 k29_0 = true := by decide +kernel
theorem single29_0 : fast roots z29.1 z29.2 d29_0 k29_0 1 = true := by decide +kernel
def q29_0 := quick z29.1 z29.2 d29_0 k29_0 2
theorem step29_0_0 : (pairRows.take 40).all q29_0 = true := by decide +kernel
theorem step29_0_1 : ((pairRows.drop 40).take 40).all q29_0 = true := by decide +kernel
theorem step29_0_2 : (((pairRows.drop 40).drop 40).take 40).all q29_0 = true := by decide +kernel
theorem step29_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q29_0 = true := by decide +kernel
theorem double29_0 : fast roots z29.1 z29.2 d29_0 k29_0 2 = true := by
  change pairRows.all q29_0 = true
  apply joinRows 40 step29_0_0
  apply joinRows 40 step29_0_1
  apply joinRows 40 step29_0_2
  exact step29_0_3
theorem checked29_0 : check roots z29.1 z29.2 d29_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table29_0 single29_0 double29_0
theorem pass29 : certify roots z29.1 z29.2 d29_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked29_0,Bool.and_self]
  · decide +kernel
theorem ready29 : ready (base roots) (OddTwo.Small.colour z29.1) z29.2 := word lab tri pass29
def z30 : ℕ × Shade := ((recBits% 11 0xe40b036021142182301a0230350488910a2042484106932214420831051843045088b108188300510a01282484808e0a41401a0320580a814), 0)
def d30_0 : Data := ⟨![[(0, 3), (6, 1), (8, 4), (4, 2), (7, 6)], [(8, 8), (0, 4), (1, 1), (6, 7), (7, 3)], [(1, 4), (5, 5), (3, 8), (8, 7), (2, 1)], [(6, 2), (2, 8), (5, 7), (3, 1), (4, 4)]], ![[[65], [65, 260]], [[192], [33, 192]], [[34], [5, 34], [34, 260]], [[40], [17, 40], [20, 40]]]⟩
def k30_0 : Cache := ![(recBits% 11 0x695d29a514628ad14a1d43685d0aa13422833c3784f0191b21640aad552a9550a5d4b295528650c919029c534a614a29051c790f11e0330650c91902e05b8b616a2d0570ad1582ac550a915029c3e07a0f21e0340660ca1782e05b0b41642b85606c0d41a0330620c01782e0420800f81e03a0700d81a),(recBits% 11 0x69652ba554a68c517a2d4568750da1742684507784f0591b22640aa954aa852ea594aa94328648c899029c52ca514928e5147a0f31e43c4780cc196328648c81702dc5b0b51682b8568ab1522a05287c0f61e83c8780ce198328640bc16c2d0590b015c1a8330640c41802f05a0881081f03c0740d819),(recBits% 11 0x1a594a694516a2b4528750ca1742683d05788f0de0bc0648c8d912ac552aa14ba96528650c9992322640a714d298524a414728c5147a0f31e43c0660cb1902dc5b0b415c2b4540a714a1f03d8780ce198328640bc1702d8590b01582a83606a0cc1883005c0b41082003e06c0d019),(recBits% 11 0x69652aa534a28c517a2d43a86d0ca1742a84d08a0f41a82bc4786f0991b21640ab154aa8530a5d4b294326648c894e29a530a594929051ca30f31e23c0660c91702dc5a0ae15a2a8548a614a1e83c8780ce1983205d0b61682c0570aa0d81a0330640c41782e05a0881082003c0740e019)]
theorem table30_0 : correct roots z30.1 d30_0 k30_0 = true := by decide +kernel
theorem single30_0 : fast roots z30.1 z30.2 d30_0 k30_0 1 = true := by decide +kernel
def q30_0 := quick z30.1 z30.2 d30_0 k30_0 2
theorem step30_0_0 : (pairRows.take 40).all q30_0 = true := by decide +kernel
theorem step30_0_1 : ((pairRows.drop 40).take 40).all q30_0 = true := by decide +kernel
theorem step30_0_2 : (((pairRows.drop 40).drop 40).take 40).all q30_0 = true := by decide +kernel
theorem step30_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q30_0 = true := by decide +kernel
theorem double30_0 : fast roots z30.1 z30.2 d30_0 k30_0 2 = true := by
  change pairRows.all q30_0 = true
  apply joinRows 40 step30_0_0
  apply joinRows 40 step30_0_1
  apply joinRows 40 step30_0_2
  exact step30_0_3
theorem checked30_0 : check roots z30.1 z30.2 d30_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table30_0 single30_0 double30_0
theorem pass30 : certify roots z30.1 z30.2 d30_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked30_0,Bool.and_self]
  · decide +kernel
theorem ready30 : ready (base roots) (OddTwo.Small.colour z30.1) z30.2 := word lab tri pass30
def z31 : ℕ × Shade := ((recBits% 11 0x390b2058084508608c0a80d01602302602c011021241a830a190a212418820c218228848890114220438620c21802804908c0ac1281a0320600b015), 4)
def d31_0 : Data := ⟨![[(6, 2), (8, 0), (3, 5), (5, 7), (4, 3)], [(5, 2), (7, 8), (1, 0), (8, 3), (0, 1)], [(3, 3), (2, 5), (7, 6), (8, 8), (4, 0)], [(2, 8), (6, 3), (7, 2), (1, 1), (0, 0)]], ![[[24], [24, 260]], [[33], [160], [160, 257]], [[264], [20, 264]], []]⟩
def k31_0 : Cache := ![(recBits% 11 0x34b295d28a3145e8b50ea1b43285509a0f415e23c2782c9191320558aad54aa8530a5d4b29552864cc919129c534a614b292520a30f21e23c0660c91902d85a8b415c2ac550a914e298528790f019c330650c81742e05b0b015c2b05506c0d4198320620c01702204007c0f01d03806c0d019),(recBits% 11 0x1a594aa94d28a3145a8ad0ea1742a83d06a0af11e1bc2780c9191aab554aa14c29752ca50ca193324640a714d296528a414728c5147a0f31e43c4660cb1943245c0b616a2b8568ab15029c3e07b0f41e43c0670cc1943205e0ba16c2c0570ac1541b0350640c01782e0440840f81e03806c0d019),(recBits% 11 0x34b294d18a2d4528750ca1742a84d07a0d415e23c3782f0191b21640ab155aa9530a5d4a192322640a714d296528a494828e514798f11e0330658ca1922e05b8b615c2b4560aa15229c530a50f61e83c8670cc1902e85c0b61682c0570ac1541b0340660c41802f05c0881082003c0740e019),(recBits% 11 0x1a594ae95529a514628bd15a1d43285d0aa1141e83505788f0de0323642c81562a9550a614ba9532864cc914e298528a414728a3d0798f21e23c0660cb194324640b816e2d8570ac1562a8540a714c1f03d87a0f21e0340660ca1782d85a0b015c2b05506c0d01983005c0b41102003e0700d81a)]
theorem table31_0 : correct roots z31.1 d31_0 k31_0 = true := by decide +kernel
theorem single31_0 : fast roots z31.1 z31.2 d31_0 k31_0 1 = true := by decide +kernel
def q31_0 := quick z31.1 z31.2 d31_0 k31_0 2
theorem step31_0_0 : (pairRows.take 40).all q31_0 = true := by decide +kernel
theorem step31_0_1 : ((pairRows.drop 40).take 40).all q31_0 = true := by decide +kernel
theorem step31_0_2 : (((pairRows.drop 40).drop 40).take 40).all q31_0 = true := by decide +kernel
theorem step31_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q31_0 = true := by decide +kernel
theorem double31_0 : fast roots z31.1 z31.2 d31_0 k31_0 2 = true := by
  change pairRows.all q31_0 = true
  apply joinRows 40 step31_0_0
  apply joinRows 40 step31_0_1
  apply joinRows 40 step31_0_2
  exact step31_0_3
theorem checked31_0 : check roots z31.1 z31.2 d31_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table31_0 single31_0 double31_0
theorem pass31 : certify roots z31.1 z31.2 d31_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked31_0,Bool.and_self]
  · decide +kernel
theorem ready31 : ready (base roots) (OddTwo.Small.colour z31.1) z31.2 := word lab tri pass31
def batch : Palette := [z28, z29, z30, z31]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready28
  · exact ready29
  · exact ready30
  · exact ready31
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B28
