module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B40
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

def z40 : ℕ × Shade := ((recBits% 11 0x390b20582b0308608c10814c0910a204248450693021242083105208308510a1140244458840c614828850094124228440540a013017), 0)
def d40_0 : Data := ⟨![[(8, 8), (7, 1), (0, 5), (6, 2), (1, 7)], [(3, 6), (8, 1), (6, 8), (7, 7), (5, 5)], [(2, 5), (1, 1), (5, 3), (7, 8), (4, 2)], [(0, 6), (8, 7), (4, 1), (2, 4), (6, 5)]], ![[[65]], [[40]], [[34], [36], [20, 34]], [[20], [65], [48, 65]]]⟩
def k40_0 : Cache := ![(recBits% 11 0x69652aa534628bd16a2b4368650ba13422833c4784f0192323644c81562ab554aa14c29752ca50ca192322640a614b294518a28f41e63c8788f0196328648c81702d85a8b415a2b0558a91502943e07b0f41e4338660ca1902e85c0b61682c8580ac1541a8330640c41802e05a0841001f03c0740e01a),(recBits% 11 0x69652ba554628bd16a2943a86d0ca1542684507a0af11e0bc0644c85902ac554aa54c29652a650c9991320538a694b294524a31451e63c8788f01943245b8b616a2d0568ab1542a0538a50f81ec3c8680cc1943205e0ba1702d8590b015c2b05506a0d0198310600bc170220420800f81e03a0700d019),(recBits% 11 0xd2ba554a694518a2f4568750da1942a84d08a0f41a82bc4784f05e0324642c81562a9550a614b295326648c899029c534a514929051ca31451e63c4780cc196324640b716a2b8550a91502943d0790f019c330650ba1702d0580ac1541b0350680c41802f05c0b4110210400740d81a),(recBits% 11 0x34b295d2aa514628b514a1d43285509a1141de13c1780c9191b22642c81562ab554aa55429852ca54c9991320534a614b294520a38f41e23c0660cb1943205c0b616a2d0570ad1582ac550a91502983e07b0f21e0340640bc1742d8590b01581a8340660c81882f05c0881001f03c0740d81a)]
theorem table40_0 : correct roots z40.1 d40_0 k40_0 = true := by decide +kernel
theorem single40_0 : fast roots z40.1 z40.2 d40_0 k40_0 1 = true := by decide +kernel
def q40_0 := quick z40.1 z40.2 d40_0 k40_0 2
theorem step40_0_0 : (pairRows.take 40).all q40_0 = true := by decide +kernel
theorem step40_0_1 : ((pairRows.drop 40).take 40).all q40_0 = true := by decide +kernel
theorem step40_0_2 : (((pairRows.drop 40).drop 40).take 40).all q40_0 = true := by decide +kernel
theorem step40_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q40_0 = true := by decide +kernel
theorem double40_0 : fast roots z40.1 z40.2 d40_0 k40_0 2 = true := by
  change pairRows.all q40_0 = true
  apply joinRows 40 step40_0_0
  apply joinRows 40 step40_0_1
  apply joinRows 40 step40_0_2
  exact step40_0_3
theorem checked40_0 : check roots z40.1 z40.2 d40_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table40_0 single40_0 double40_0
theorem pass40 : certify roots z40.1 z40.2 d40_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked40_0,Bool.and_self]
  · decide +kernel
theorem ready40 : ready (base roots) (OddTwo.Small.colour z40.1) z40.2 := word lab tri pass40
def z41 : ℕ × Shade := ((recBits% 11 0xe42c83902c0d8084504a0840a81301581a82502885102122824c08510820c30860092122240440870c41842984a08a110158260480640b015), 4)
def d41_0 : Data := ⟨![[(8, 0), (6, 7), (7, 5), (1, 3), (4, 1)], [(7, 1), (8, 8), (4, 0), (0, 7), (5, 2)], [(3, 7), (6, 0), (2, 3), (8, 1), (7, 2)], [(1, 7), (0, 1), (3, 2), (6, 6), (2, 0)]], ![[[66]], [[33], [257]], [[136]], [[5], [6], [5, 10]]]⟩
def k41_0 : Cache := ![(recBits% 11 0x34b295d2aa534628bd15a1d43285d09a1141e833c4786f0192323642c81562a9550a614ba9552864cc919029c528a494828e514798f11e0330658ca1922e05b8b61682b0558aa1522a0538a614a1ec3d0790f019c330650c81702d85a0ae1582a8360680cc190310600b81682204007c0f01d03806c0d019),(recBits% 11 0x1a594ae95528a3145e8b514a1d4368650aa0f415e23c3784c8d91321558aad552a9530a5d4b295326644c814e29a530a594a29251ca31451e63c4780cb1923205b0b51682b4560ab14e2943e07b0f21e0340670c81782e85b0b41642b05506c0d41a0320620bc1702d0420800f81e03a06c0d019),(recBits% 11 0x1a594aa94d18a2b4528750ca1742a83d06a0af0de13c0646c8990b20556aa54ba9552864cc919029c534a614a292520a39451e83cc790f11e0330658ca1702dc5a8ae1582ac550a915029c530a50f81ec3d0790d019c328640bc1742e05b0b41642c0560aa0d81a8340660c41802f05c0840f81e03a0700d019),(recBits% 11 0x69652ba534a28bd16a2b4528750ca1742684505788f09e0bc0648c8990b20558aad54aa852ea594aa94328644c814e29852ca494728a3d0798f21e23c0658c91902dc5b0b515c2b4560a915029c5287c0f21e0338660ca1902f05d0b816c2c8580ae1541b0350660c41802d04207c0d819)]
theorem table41_0 : correct roots z41.1 d41_0 k41_0 = true := by decide +kernel
theorem single41_0 : fast roots z41.1 z41.2 d41_0 k41_0 1 = true := by decide +kernel
def q41_0 := quick z41.1 z41.2 d41_0 k41_0 2
theorem step41_0_0 : (pairRows.take 40).all q41_0 = true := by decide +kernel
theorem step41_0_1 : ((pairRows.drop 40).take 40).all q41_0 = true := by decide +kernel
theorem step41_0_2 : (((pairRows.drop 40).drop 40).take 40).all q41_0 = true := by decide +kernel
theorem step41_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q41_0 = true := by decide +kernel
theorem double41_0 : fast roots z41.1 z41.2 d41_0 k41_0 2 = true := by
  change pairRows.all q41_0 = true
  apply joinRows 40 step41_0_0
  apply joinRows 40 step41_0_1
  apply joinRows 40 step41_0_2
  exact step41_0_3
theorem checked41_0 : check roots z41.1 z41.2 d41_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table41_0 single41_0 double41_0
theorem pass41 : certify roots z41.1 z41.2 d41_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked41_0,Bool.and_self]
  · decide +kernel
theorem ready41 : ready (base roots) (OddTwo.Small.colour z41.1) z41.2 := word lab tri pass41
def z42 : ℕ × Shade := ((recBits% 11 0x3902c0c2382304205408602c01412814448490820f2845008510620a308608c01422804908810c210310610a61142202a0520a01281a0320580a814), 3)
def d42_0 : Data := ⟨![[(0, 4), (7, 2), (5, 8), (6, 7), (2, 1)], [(8, 6), (1, 2), (3, 5), (7, 7), (6, 1)], [(8, 4), (5, 0), (0, 1), (4, 2), (6, 8)], [(8, 7), (7, 0), (2, 2), (3, 1), (4, 4)]], ![[[5], [36], [5, 160]], [[10], [258], [10, 65]], [[257], [20, 257], [80, 257]], [[136], [5, 136]]]⟩
def k42_0 : Cache := ![(recBits% 11 0x1a594ae94d28a2f45a8ad14a1d4368650ba1542684507a0cf11e13c0648c8d902ac556aa94ba96528650c9191320538a614b29251ca30f41e23c0660cb1923205b8b515a2ac550a91502983e07b0f41e43c0670ca1902f05d0b816c2d0590b015c2b0360680cc190310600bc1082003e0780d81a),(recBits% 11 0x34b295d29a3145e8b515a1d43684d08a0f419e13c1780c9191321558aa55429852aa50c9991320534a614a29051ca30f41e43c4780cc196324640b816e2d85a8b415a2b0550a91502985287c0f61e4340670cc1943205e0ba1702d0590b015c2b05506c0c81883005a0881082003a06c0d019),(recBits% 11 0xd2ba554a68c517a2d4568750da1942e84d08786f09e0bc0648c8d91320558aad552a9530a5d4b295528648c899029a530a594828c5147a0f21e0330658ca1902e05b8b615c2b4550a91502943e07a0f21e0330650c81782e05a0b21582a83606a0d0198320620b8168220420800f81e03a0700d019),(recBits% 11 0x1a594aa94d18a2f4568750da1942e84d08a0ef11e1bc2780c9191b22640aa95429852ea50c9992322640a694c296528a494828e518a28f31e43c4660ca1923205b8b51682b8560ab1542a4540a714c2943d0790f019c328640ba1702d0580ae1582a8360680cc1882e05a0881081f03c0740e01a)]
theorem table42_0 : correct roots z42.1 d42_0 k42_0 = true := by decide +kernel
theorem single42_0 : fast roots z42.1 z42.2 d42_0 k42_0 1 = true := by decide +kernel
def q42_0 := quick z42.1 z42.2 d42_0 k42_0 2
theorem step42_0_0 : (pairRows.take 40).all q42_0 = true := by decide +kernel
theorem step42_0_1 : ((pairRows.drop 40).take 40).all q42_0 = true := by decide +kernel
theorem step42_0_2 : (((pairRows.drop 40).drop 40).take 40).all q42_0 = true := by decide +kernel
theorem step42_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q42_0 = true := by decide +kernel
theorem double42_0 : fast roots z42.1 z42.2 d42_0 k42_0 2 = true := by
  change pairRows.all q42_0 = true
  apply joinRows 40 step42_0_0
  apply joinRows 40 step42_0_1
  apply joinRows 40 step42_0_2
  exact step42_0_3
theorem checked42_0 : check roots z42.1 z42.2 d42_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table42_0 single42_0 double42_0
theorem pass42 : certify roots z42.1 z42.2 d42_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked42_0,Bool.and_self]
  · decide +kernel
theorem ready42 : ready (base roots) (OddTwo.Small.colour z42.1) z42.2 := word lab tri pass42
def z43 : ℕ × Shade := ((recBits% 11 0xe42c83902c042284302603b0260088d0921141c4c49810b20a30c50892112220430850c01442504908c110150290500680c014), 0)
def d43_0 : Data := ⟨![[(8, 5), (6, 6), (5, 7), (7, 3), (4, 4)], [(3, 5), (0, 3), (7, 2), (2, 7), (8, 4)], [(8, 3), (6, 4), (0, 7), (1, 1), (2, 8)], [(3, 4), (5, 5), (4, 3), (6, 7), (7, 1)]], ![[[192], [36, 192], [48, 192]], [], [[5], [66], [257]], [[24], [192], [24, 192]]]⟩
def k43_0 : Cache := ![(recBits% 11 0x69652ba554628bd16a2b43a86d0ca1742684507a0cf11e1324642c81562aa552aa14c29652864cc919029c534a614a292520a39451e63c4780cc196324640b716a2d0570ab1542a4540a50f61e83c8780ce198328640ba1702d0580ae1581b0350660c81883005e0b8168220420800f81d03806c0d019),(recBits% 11 0x1a574aa94d16a2b45286d0ba1542283d05788f0de0b24646c85902ac556aa54c295528650c9992322640a714d29852ca51492905147a0f31e43c4780cc1963245b0b51682b8568ac1542a4540a714a1f03d87a0f21a0328640bc1742e05b0b41642c05706c0d0198310600bc1102003e0740d819),(recBits% 11 0xd2ca574aa94d17a2d4568750ca17422833c4786f09e0324646c8990b20556aa954aa852ea594aa9432864cc9190298528a494828a3cc790f11e0330658ca1923205b8b61682b8560ab1522a0530a50f81e83c8780ce198328640bc1702d85a0b21602b05506c0cc190310600b81682003e0780d019),(recBits% 11 0x69652ba554a68c517a2d4568a50ea1b43285d0aa1342283d06a0af09e0323644c8155aaa552a5d4b295528650c899029c530a594a29251ca31451e83cc780cc1963285c0b716c2b8568aa1522a0538a50f61e4340670ca1902f05d0b61682c8580aa0d81a0330620c01782e0440841001e03806c0d019)]
theorem table43_0 : correct roots z43.1 d43_0 k43_0 = true := by decide +kernel
theorem single43_0 : fast roots z43.1 z43.2 d43_0 k43_0 1 = true := by decide +kernel
def q43_0 := quick z43.1 z43.2 d43_0 k43_0 2
theorem step43_0_0 : (pairRows.take 40).all q43_0 = true := by decide +kernel
theorem step43_0_1 : ((pairRows.drop 40).take 40).all q43_0 = true := by decide +kernel
theorem step43_0_2 : (((pairRows.drop 40).drop 40).take 40).all q43_0 = true := by decide +kernel
theorem step43_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q43_0 = true := by decide +kernel
theorem double43_0 : fast roots z43.1 z43.2 d43_0 k43_0 2 = true := by
  change pairRows.all q43_0 = true
  apply joinRows 40 step43_0_0
  apply joinRows 40 step43_0_1
  apply joinRows 40 step43_0_2
  exact step43_0_3
theorem checked43_0 : check roots z43.1 z43.2 d43_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table43_0 single43_0 double43_0
theorem pass43 : certify roots z43.1 z43.2 d43_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked43_0,Bool.and_self]
  · decide +kernel
theorem ready43 : ready (base roots) (OddTwo.Small.colour z43.1) z43.2 := word lab tri pass43
def batch : Palette := [z40, z41, z42, z43]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready40
  · exact ready41
  · exact ready42
  · exact ready43
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B40
