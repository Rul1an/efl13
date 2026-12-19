module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B64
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

def z64 : ℕ × Shade := ((recBits% 11 0xe42b056021041182101a02b02602a0d08a0d4184c898930212410600a11402484888a0c41802984a0921202282a05209c0c016), 0)
def d64_0 : Data := ⟨![[(4, 3), (0, 7), (2, 5), (6, 8), (5, 2)], [(6, 4), (8, 7), (0, 5), (7, 1), (1, 8)], [(7, 5), (4, 6), (5, 7), (8, 2), (3, 4)], [(1, 5), (7, 7), (3, 2), (8, 8), (6, 3)]], ![[[17], [20]], [[65], [18, 65]], [[24]], [[66], [66, 160]]]⟩
def k64_0 : Cache := ![(recBits% 11 0x69652ba554a694518a2f4568750da1942e85509a1141e82bc4784f05e0322642c81562ab554aa55429752aa50ca192322530a594a29251ca28f31e43c4658ca1922dc5a8b415a2b0558aa15029c5287c0f61e4340650bc1742e0580ae0d81a8340660c81882f05a0881081f03c0740e019),(recBits% 11 0xd2ca554a28c517a2d45286d0ca1542684505788f09e0b22642c81562aa552aa14c29652aa50ca193324644a694c296524a30f41e43c4780cc196328648c81702dc5b0b51682b4560ab1522a0530a50f81ec3c8780ce198328640ba1702d0590b01582a8350680cc1903005c0b41001f03c0740e01a),(recBits% 11 0x34aa94d28a3145a8ad14a1d43285d0aa1341e82bc4786f0992323642aad552a9530a594a994326648c814e29852ca514929051ca31451e83cc780cb1923205c0b71682b4558aa1522a0530a50f61e8340670cc1902f05d0b41642b85506a0d01903005e0b8168220420800f81e03806c0d019),(recBits% 11 0x696529a5145a8ad14a1d43285d09a0f41a82bc3784f0192322640ab155aa8530a5d4a193324644c814d296520a394628a3d0798f21e23c0658c91902e05b8b616a2d0570ad1582ac548a814e2985287c0f61e4340660ca1902f05d0b81642c0560aa0d81a8330620b8168220420800f81d03806c0d019)]
theorem table64_0 : correct roots z64.1 d64_0 k64_0 = true := by decide +kernel
theorem single64_0 : fast roots z64.1 z64.2 d64_0 k64_0 1 = true := by decide +kernel
def q64_0 := quick z64.1 z64.2 d64_0 k64_0 2
theorem step64_0_0 : (pairRows.take 40).all q64_0 = true := by decide +kernel
theorem step64_0_1 : ((pairRows.drop 40).take 40).all q64_0 = true := by decide +kernel
theorem step64_0_2 : (((pairRows.drop 40).drop 40).take 40).all q64_0 = true := by decide +kernel
theorem step64_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q64_0 = true := by decide +kernel
theorem double64_0 : fast roots z64.1 z64.2 d64_0 k64_0 2 = true := by
  change pairRows.all q64_0 = true
  apply joinRows 40 step64_0_0
  apply joinRows 40 step64_0_1
  apply joinRows 40 step64_0_2
  exact step64_0_3
theorem checked64_0 : check roots z64.1 z64.2 d64_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table64_0 single64_0 double64_0
theorem pass64 : certify roots z64.1 z64.2 d64_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked64_0,Bool.and_self]
  · decide +kernel
theorem ready64 : ready (base roots) (OddTwo.Small.colour z64.1) z64.2 := word lab tri pass64
def z65 : ℕ × Shade := ((recBits% 11 0x390b2042184104605409808c0980a8044683906a0c2804c885906208304510a01242444488810e188308600a61282304504a0600a814), 1)
def d65_0 : Data := ⟨![[(1, 2), (2, 7), (7, 4), (6, 3), (3, 6)], [(8, 8), (7, 2), (5, 4), (6, 7), (4, 3)], [(8, 4), (0, 0), (2, 5), (5, 7), (6, 2)], [(8, 7), (7, 3), (4, 0), (1, 5), (0, 4)]], ![[[192], [192, 260]], [[48], [48, 66]], [[65], [260], [33, 260]], [[18], [18, 264]]]⟩
def k65_0 : Cache := ![(recBits% 11 0x695529a514628bd16a1b43285d09a1141e83505782f0192323642c8155aa9550a614ba94328648c899029c530a594928e518a28f41e63c8788cb194324640b716c2d0570ac1562a4540a714c2943d87a0f01a0338660c81782e85b0b015c2b05506a0d01983005e0b8110210400740d819),(recBits% 11 0x1a574aa94d18a2f45a8750da1942e84d08a0f419e23c2780c9191b20558aad5529852ea594a192322640a714c296524a394628a3cc780cc196324640b816e2d45a0ad1562a8548a814c1e83c8780ce1983285d0b61682c0570ac1541b0350680cc190310600bc168220420800f81e03806c0d019),(recBits% 11 0xd2ca574aa94d17a2b43a86d0ca1742684507786f09e0bc0648c8990b20558aad552a9550a614ba94326648c899029a530a594a290514790f11e0330648c81702d45a0ae1582ac550a914e2943e07a0f21e0340670ca1902f05d0b816c2c8580ae1541b0350680c81802f05a0881081f03c0740e019),(recBits% 11 0xd2ca574aa8c517a2d4568750ca1742283d06788f0de13c0648c8d91320558aad552a8530a5d4a194326644c814e29852ca514728c5147a0f31e23c0660ca1923205c0b716c2d45a0ae1582a8540a714c2943e07b0f21a0338650c816c2d0580ac1541b0330640c01782e05a0881001f03c0700d819)]
theorem table65_0 : correct roots z65.1 d65_0 k65_0 = true := by decide +kernel
theorem single65_0 : fast roots z65.1 z65.2 d65_0 k65_0 1 = true := by decide +kernel
def q65_0 := quick z65.1 z65.2 d65_0 k65_0 2
theorem step65_0_0 : (pairRows.take 40).all q65_0 = true := by decide +kernel
theorem step65_0_1 : ((pairRows.drop 40).take 40).all q65_0 = true := by decide +kernel
theorem step65_0_2 : (((pairRows.drop 40).drop 40).take 40).all q65_0 = true := by decide +kernel
theorem step65_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q65_0 = true := by decide +kernel
theorem double65_0 : fast roots z65.1 z65.2 d65_0 k65_0 2 = true := by
  change pairRows.all q65_0 = true
  apply joinRows 40 step65_0_0
  apply joinRows 40 step65_0_1
  apply joinRows 40 step65_0_2
  exact step65_0_3
theorem checked65_0 : check roots z65.1 z65.2 d65_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table65_0 single65_0 double65_0
theorem pass65 : certify roots z65.1 z65.2 d65_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked65_0,Bool.and_self]
  · decide +kernel
theorem ready65 : ready (base roots) (OddTwo.Small.colour z65.1) z65.2 := word lab tri pass65
def z66 : ℕ × Shade := ((recBits% 11 0xe40b0508a10c1282304202a82502a011121141c830a19312604248310514428049091116214420610a41282484608a110150290500900c017), 2)
def d66_0 : Data := ⟨![[(0, 4), (6, 7), (3, 0), (1, 3), (2, 5)], [(4, 3), (8, 5), (6, 1), (7, 6), (3, 8)], [(7, 8), (8, 3), (6, 5), (2, 0), (5, 1)], [(1, 4), (0, 0), (8, 8), (7, 3), (4, 5)]], ![[[10], [5, 10], [10, 20]], [[80], [264], [80, 264]], [[192], [33, 192]], [[258]]]⟩
def k66_0 : Cache := ![(recBits% 11 0xd2ca574a694517a2d4528750ba1542684507a0cf11e1bc0648c8d91320558aad54a9752ca554a194326648c814e298528a494828e3d0798f11e032c648c816e2d85a8b415c2b0558aa15229c5307c0f61e43c0670cc1942f05c0b61682c8580ae0d8190310600b81001f03c0700d81a),(recBits% 11 0xd2aa514628bd16a2943a86d0ca1542684507a0af11e0bc0648c8990b20554aa55429852ca554a193322538a694b294524a31451e83cc790f1196328640b816c2d45a0ad1582ac550a915029c5307b0f41e4340670cc1942f05c0b61642c0570ac0d41a0330640c01702d0440840f81e03806c0d019),(recBits% 11 0x69652ba554a28c516a2943a8650aa1342283d05788f0591b22642ab155aaa552a614b29532864cc894e29a52ca5149290518a28f21e23c0658c91902d85a8b415a2b0558a814e2943e07b0f41e43c0680cc1943205e0ba1702d85a0b21602b8560aa0d81a8340660c81802f05c0b41001f03c0740d81a),(recBits% 11 0x1a594ae94d28a3145e8ad14a1d43684d08a0af11e13c0648c8990b20558aa954a9852ca554a193322640a714d29852ca494828e514798f21e032c650c91902e05b8b616a2d0570ad1562a4538a50f61e83c8780ce1983285d0b816c2c0570aa0d81a8340660c41802f05a0881082003e0740e019)]
theorem table66_0 : correct roots z66.1 d66_0 k66_0 = true := by decide +kernel
theorem single66_0 : fast roots z66.1 z66.2 d66_0 k66_0 1 = true := by decide +kernel
def q66_0 := quick z66.1 z66.2 d66_0 k66_0 2
theorem step66_0_0 : (pairRows.take 40).all q66_0 = true := by decide +kernel
theorem step66_0_1 : ((pairRows.drop 40).take 40).all q66_0 = true := by decide +kernel
theorem step66_0_2 : (((pairRows.drop 40).drop 40).take 40).all q66_0 = true := by decide +kernel
theorem step66_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q66_0 = true := by decide +kernel
theorem double66_0 : fast roots z66.1 z66.2 d66_0 k66_0 2 = true := by
  change pairRows.all q66_0 = true
  apply joinRows 40 step66_0_0
  apply joinRows 40 step66_0_1
  apply joinRows 40 step66_0_2
  exact step66_0_3
theorem checked66_0 : check roots z66.1 z66.2 d66_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table66_0 single66_0 double66_0
theorem pass66 : certify roots z66.1 z66.2 d66_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked66_0,Bool.and_self]
  · decide +kernel
theorem ready66 : ready (base roots) (OddTwo.Small.colour z66.1) z66.2 := word lab tri pass66
def z67 : ℕ × Shade := ((recBits% 11 0x721641c810820941081701602302602a0d11220424830a113121242083104184300508a01242444508610a210318510a0124230450540a413017), 3)
def d67_0 : Data := ⟨![[(3, 7), (0, 0), (7, 2), (2, 1), (8, 6)], [(6, 7), (1, 5), (5, 1), (8, 2), (4, 0)], [(0, 2), (7, 0), (1, 7), (4, 1), (6, 8)], [(5, 2), (3, 0), (6, 1), (2, 7), (8, 4)]], ![[[264]], [[18], [48], [18, 33]], [[18], [18, 160], [18, 192]], [[264], [33, 264], [36, 264]]]⟩
def k67_0 : Cache := ![(recBits% 11 0x695529a2d4568a50da1942e85508a0f415e1bc1780c9191b21640ab155aa9530a554a194326648c899029c534a614b294524a414728a3d0798f21e23c0660cb1943245b0b51682b8568ac1562a8548a814e1f03d87a0f21a0330650c81782e85b0b41602b85506a0d0198310600bc1102003c0740d819),(recBits% 11 0x696529a514628b514a1d43285509a0f41a82bc4786f09e0b24646c85902ac556aa95429852ea594aa94326648c894e29a530a494828e3cc780cc196324640b816e2d45a0ae15a2a8548a814c1ec3d0790f019c330650c81702d0580ae1582a83606a0d0190310600bc1702d0420800f01d03806c0d019),(recBits% 11 0x69652aa534a28c517a2d4568a50da1742a84d08a0f419e1bc2780c8d91320558aad552a8530a5d4b294324644c814d296528a414728c3d0790f11e0330658ca1923205c0b716c2d45a0ae15a2ac550a91502983d0790f01a0330650c81782d8590ae1581b0350660c81883005e0b81102103c0700d81a),(recBits% 11 0x695d28a2d4568a50da1942e85508a0f41a82bc4786f05e0324646c8990aac556aa95429652aa50c9991320538a694b294524a414628a3d0798f21e2330658ca1702d85a8ad1582ac548a714c1f03d87a0f01a0330650c81782e85c0b61642c0570ac1541b0350680c81802f05a0881001e03a06c0d019)]
theorem table67_0 : correct roots z67.1 d67_0 k67_0 = true := by decide +kernel
theorem single67_0 : fast roots z67.1 z67.2 d67_0 k67_0 1 = true := by decide +kernel
def q67_0 := quick z67.1 z67.2 d67_0 k67_0 2
theorem step67_0_0 : (pairRows.take 40).all q67_0 = true := by decide +kernel
theorem step67_0_1 : ((pairRows.drop 40).take 40).all q67_0 = true := by decide +kernel
theorem step67_0_2 : (((pairRows.drop 40).drop 40).take 40).all q67_0 = true := by decide +kernel
theorem step67_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q67_0 = true := by decide +kernel
theorem double67_0 : fast roots z67.1 z67.2 d67_0 k67_0 2 = true := by
  change pairRows.all q67_0 = true
  apply joinRows 40 step67_0_0
  apply joinRows 40 step67_0_1
  apply joinRows 40 step67_0_2
  exact step67_0_3
theorem checked67_0 : check roots z67.1 z67.2 d67_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table67_0 single67_0 double67_0
theorem pass67 : certify roots z67.1 z67.2 d67_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked67_0,Bool.and_self]
  · decide +kernel
theorem ready67 : ready (base roots) (OddTwo.Small.colour z67.1) z67.2 := word lab tri pass67
def batch : Palette := [z64, z65, z66, z67]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready64
  · exact ready65
  · exact ready66
  · exact ready67
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B64
