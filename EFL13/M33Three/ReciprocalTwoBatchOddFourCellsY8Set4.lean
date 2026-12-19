module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B64
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z64 : ℕ × Shade := ((recBits% 11 0x1d05a06a1541a810c204c06614c2120a40444810c1121222440508a0122220438630a41282484504c0941201b02c0500680c), 0)
def d64_0 : Data := ⟨![[(2, 6), (5, 7), (8, 8), (3, 5), (4, 1)], [(3, 6), (7, 8), (1, 7), (5, 5), (6, 1)], [(7, 7), (6, 6), (1, 4), (4, 5), (8, 3)], [(6, 8), (8, 5), (0, 6), (2, 7), (7, 2)]], ![[[24], [24, 36]], [[34], [24, 34], [34, 136]], [[18], [144], [96, 144]], [[5], [5, 72]]]⟩
def k64_0 : Cache := ![(recBits% 11 0x68750da1742a84d08a0d41569ad25a2b41562aa552aa14c29752ca554428750ca14f21e33c4780b616a2d25a0ac1572ac554a494828e518a28f31e43c0660ca1902e05b8b615a2b0550a91502943c8780ce1983285d0b816c2c0570ac1541b0340660c81882f05a0881081f03a06c0d0130240440800f),(recBits% 11 0x68750da1742a84d08a0f41a82ad45a6b49682ac556aa94c29752ca514428750a788f09e02d65a8b49572ac554aa14828e518a28f41e43c4780cc1943245c0b616a2d0558aa15229c5287c0f61e8340670cc1943205e0ba16c2c8580ae1582a83606a0cc1883005c0881081e03a06c0d0190260480800f),(recBits% 11 0x343685d0aa1141a82ad25a2ab155aa9530a5d4b295512a2143a863c878cf016c2d65a8b41572ac550a494828e5147a0f21e23c0658ca1923205c0b716c2d45a0ae15a2ac550a915029c530a50f81e83c8780d01943205e0b41642b8560aa0d81a8330640c41802f05c0881081f03c0740d81a0320480800f),(recBits% 11 0x686d0ca15426845055a6b4968ad0556aa954aa852ca554a28850ca14f21e33c4784b596a2d2560ab155292520a30f41e63c8788f019832c650c91902d85a8b415c2b4560ab1542a4540a60f81ec3d0790d0198328640bc1742d85a0b01582a83606a0d0198320620b81682204007c0e8190260480800f)]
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
def z65 : ℕ × Shade := ((recBits% 11 0x3a0b40d41a810ce05408808c2984b084808891021140c60490112220418828c21802845009010e1482484608a110150250340640680c), 1)
def d65_0 : Data := ⟨![[(6, 8), (8, 0), (5, 7), (7, 3), (0, 5)], [(4, 6), (1, 8), (2, 3), (3, 7), (8, 4)], [(5, 4), (6, 0), (7, 8), (2, 7), (8, 2)], [(7, 0), (8, 7), (4, 8), (6, 4), (3, 6)]], ![[[33]], [[6], [10], [20]], [[96], [132], [34, 132]], [[24]]]⟩
def k65_0 : Cache := ![(recBits% 11 0xd0da1942a84507a0ab51692d15a0aa954aa8530a594aa9450ea19429e43c6784b616b2d45a4ab9562aa520a39461e63c4780cc1923205c0b716a2d0570ad1542a05307c0f61e83c0680ce198328640bc1742e05b0b41602b05506c0d41a0330640c01782e05a0881082003e0780e01b0320440800f),(recBits% 11 0xd0da1942a84507a0d4156a2d35a4b45562aa552aa14c29752aa514428750ca14f21e33c4784f016c2d45a4b41582ae554aa14929051ca30f41e63c8788cc1923205c0b716a2d0570ad1582a8548a814e2943e07a0f219c3285e0ba1702c8570ac0d01903105e0b8168220420740e01a03204c0900f),(recBits% 11 0x686d0ca1742a84507a0d4156a2d35a2b41562ab552aa14aa94512a21431e33c45b0b596a2d0560ab154292520a39451e83cc790f119832c650c91702d85a8ae15a2b0548a814c1f03d87a0f01a0330650ba1702d85a0b215c2b05506c0d41a0330600bc1702d0440800f81e03a06c0c8130240440800f),(recBits% 11 0x1a1d4368650aa1342283d055a8b4d68aab554aa54c29752ca5544a8750c790f11e13c05a8b49682b0558aa95428e518a28f41e63c4780cb194324640b816e2d85a8b415c2b4560ab1522a0530a50f61e4340650c81782e85b0b41642c0550680cc1903005e0b81682104007c0f01d03806c0d0130240440800f)]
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
def z66 : ℕ × Shade := ((recBits% 11 0x1d05a06a0c3286101185a2142484508206408608c0980244484880c2146224428840c4184300510a0120238290500980d01602a0380680c), 0)
def d66_0 : Data := ⟨![[(8, 3), (4, 5), (6, 4), (7, 1), (1, 6)], [(7, 4), (3, 1), (2, 8), (8, 7), (5, 5)], [(0, 2), (6, 3), (8, 8), (1, 5), (4, 6)], [(8, 4), (2, 2), (5, 1), (7, 3), (6, 5)]], ![[[18]], [[40], [132], [40, 132]], [[17], [10, 17]], [[68]]]⟩
def k66_0 : Cache := ![(recBits% 11 0x686d0ca1742683d065a8b49682ac554aa55429852ca554a28950ea14f21e33c2780b59692d0560aa954292520a31451e83cc780cc196328648c81702dc5b0b51682b4560ab1542a4540a714c1f03d87a0f01a0338660b81682c8580ae1541a8340660c41802e05a0840f81e03806c0d0190240440800f),(recBits% 11 0x343a8650ba1542683d055a8b4d692d1558aad5529852aa2143a863c4784f016c2d65a8b41582ae550a494828e518a28f31e43c4658c816e2d45a0ad1582ac550a814e2985287c0f41e0340670ca1902f05d0b81682c8580ac1541b0350680c81883005e0881081f03a0700d0190260440800f),(recBits% 11 0x1a1d42e85509a1141969ad25a2b41562ab554aa54c29752ca554a28950ea18f21e33c4780b596a2d0560ab9562a8524a41471e63c8788f019832c648c81702dc5b0b51682b8560ab1522a05387b0f41e43c0670cc1902e05b0b41602b0360680c81883005e0b81102003e0780e01b03404c08810),(recBits% 11 0x68750da1942e84d08a0cb51692d15a0ab1552a8530a594a28750ca14f19e13c05acb51692d055caa14828e518a28f41e63c4660cb1923205c0b71682b8568aa1522985287c0f61e83c8780d01983205e0ba16c2d0590b015c2b05506c0d0198320620c01782e0440841001d03806c0c8130240440800f)]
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
def z67 : ℕ × Shade := ((recBits% 11 0x3506a04328630c20440680ac2521a224248450320430460091121226410610c11422404588610a210300520a01281502804e0580680c), 1)
def d67_0 : Data := ⟨![[(5, 4), (8, 2), (3, 3), (6, 7), (1, 6)], [(8, 8), (7, 7), (5, 3), (3, 0), (2, 2)], [(6, 0), (8, 4), (2, 3), (0, 2), (4, 7)], [(7, 3), (1, 7), (6, 4), (8, 5), (4, 2)]], ![[[40], [72]], [[40], [40, 144]], [[5], [17]], [[18], [18, 129]]]⟩
def k67_0 : Cache := ![(recBits% 11 0x686d0ca1542283d055a8b4d692d15a0ab155aa952ea594aa94512a2143a8650a790f11e12d25a0ac1562aa550a494728c514798f21e2330658b816e2d85a8ad1582ac548a714c1f03d8790f01a0338660ca1902e85c0b61642c0570ac1541a8330640c41802e05a0841001f03c0740e01b0340480800f),(recBits% 11 0x343a86d0ca1742684507a0cb5169ad2558aa95429752ca5144a8850ea14f21e33c2780b616a2d25a0ab9562aa524a414728c5147a0f31e23c0648c816e2d45a0ae15a2ac548a814a1f03d0790f019c330650c81782e85c0b61682c8570ac1541b0340660c81882f05c0800f81e03806c0d0190260480800f),(recBits% 11 0x68750da1942a84d07a0ab4d692d15a0ab155aaa550a614ba95528a2543a8650a790f19e23c25b0b596a2d2560ab95529251ca30f31e43c4780cc194324640b816e2d45a0ae15a2b0558aa14e2985287b0f41e43c0670ca1902e85c0b415c2b03606a0d0198320620bc1702d0440840f81d03204c0800f),(recBits% 11 0x1a1d43285509a0f41a82ad35a4b45562ab552a614ba9652aa2543a863c8784f016c2d65a4b41582ae554aa149290518a28f31e43c4780cb194324640b816e2d85a8b415c2b4560aa1522a0538a50f61e83c8780cc1943205d0b41602b8560aa0d81a0320620c01782e05a0881082003c0740e01a03204c09011)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B64

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B68
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z68 : ℕ × Shade := ((recBits% 11 0x741680a810c60540981101d852414208190298324448089111220414510a11402444808a112210310610a61242404608a110158250480680c016), 7)
def d68_0 : Data := ⟨![[(3, 4), (7, 8), (8, 3), (2, 0), (6, 6)], [(4, 5), (3, 1), (7, 3), (8, 6), (5, 4)], [(2, 6), (1, 2), (6, 3), (8, 0), (4, 4)], [(8, 4), (6, 0), (0, 5), (1, 1), (5, 2)]], ![[[136]], [[24], [24, 36]], [[18]], [[3], [33], [65]]]⟩
def k68_0 : Cache := ![(recBits% 11 0x1a1d43685d0aa1342282ad45a6b49682ac554a614b294510a1d429e33c4780b596a2d2558aa95429051ca31451e83c8788f019832c650c91702d45a0ad1582ac550a915029c530a50f61e83c8680cc1902f05d0b61682c8580ae1582a83606a0d01883005c0881001f03c0740d81a0260440800f),(recBits% 11 0xd0ea1942e85509a0f41a82ad45a6b45562ab550a614ba94512a19429e33c4784f016c2d65a8ac1572ac554aa14929051ca31451e63c8788cb1943205b8b51682b0558aa15029c5287c0f41a0338660ca1782e85b0b21602b85606c0d41a0320620c0168220420800f81c0360680c8130240440800f),(recBits% 11 0x1a1d43285509a0f41a82ad35a4b41562aa552aa14c29752ca5544a8850ea18f21e33c2780b616b2d25a0ac1572aa524a41451e43c4780cc196328648c81702dc5a8ae15a2b0548a814e2985287b0f41e4338660ca1742d0580ae1582a83606a0d0190310600b8168220420800e01b03404c0880f),(recBits% 11 0x1a1d43285d09a1141969ad25a2b41562ab554aa14c29652aa5144a8850ca14f19e23c05b0b59682b055cab154290514798f21e032c650c91902dc5b0b51682b0558aa14c2943e07b0f41e43c0680ce198328640bc1702d85a0b21602b05506c0d0198320620c01702d04407c0f01d0380680980f)]
theorem table68_0 : correct roots z68.1 d68_0 k68_0 = true := by decide +kernel
theorem single68_0 : fast roots z68.1 z68.2 d68_0 k68_0 1 = true := by decide +kernel
def q68_0 := quick z68.1 z68.2 d68_0 k68_0 2
theorem step68_0_0 : (pairRows.take 40).all q68_0 = true := by decide +kernel
theorem step68_0_1 : ((pairRows.drop 40).take 40).all q68_0 = true := by decide +kernel
theorem step68_0_2 : (((pairRows.drop 40).drop 40).take 40).all q68_0 = true := by decide +kernel
theorem step68_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q68_0 = true := by decide +kernel
theorem double68_0 : fast roots z68.1 z68.2 d68_0 k68_0 2 = true := by
  change pairRows.all q68_0 = true
  apply joinRows 40 step68_0_0
  apply joinRows 40 step68_0_1
  apply joinRows 40 step68_0_2
  exact step68_0_3
theorem checked68_0 : check roots z68.1 z68.2 d68_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table68_0 single68_0 double68_0
theorem pass68 : certify roots z68.1 z68.2 d68_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked68_0,Bool.and_self]
  · decide +kernel
theorem ready68 : ready (base roots) (OddTwo.Small.colour z68.1) z68.2 := word lab tri pass68
def z69 : ℕ × Shade := ((recBits% 11 0x740e80a870ca1840680ac2984a42442840c092020a410610c01242444808810c188308510a0128248480880ac130250480680b80d), 0)
def d69_0 : Data := ⟨![[(3, 3), (8, 4), (7, 5), (6, 7), (5, 6)], [(3, 4), (6, 5), (2, 2), (7, 8), (8, 7)], [(1, 5), (4, 2), (8, 1), (2, 6), (6, 4)], [(7, 7), (8, 2), (1, 3), (0, 5), (5, 8)]], ![[], [[136]], [[6], [6, 17]], [[3], [3, 36]]]⟩
def k69_0 : Cache := ![(recBits% 11 0x343a86d0ca1542283d055a8b4d682ac556aa54c29752aa5144a8850ca14f11e13c05b0b51692b0558aa95429251ca30f31e23c0658ca1922d85a8b415a2b0558aa15029c5287b0f41e4340670cc1942f05c0b61682c8580ae1582a83606a0d01983105e0b8110210400780e81c0360680c8130240440800f),(recBits% 11 0x686d0ca1742a84507a0d4156a2d25a2ab154a9852aa5144a8750ca14f21e33c05b0b596a2b055caa14929051ca28f41e63c8780cc196328648b716a2d0570ad1582ac550a915029c5307c0f61e83c8680ce1943205d0b816c2d0590b015c2b05506c0d01983005e0b81102103e0740d0190260480800f),(recBits% 11 0x343a86d0ba1341a82ad35a4b41562ab554aa14c295528a254428750ca14f19e23c05acb49682ac554aa14828e518a28f41e63c8660cb194324640b816c2d45a0ae15a2ac540a714c2943e07a0f01a0330640bc1742e0590b01541b0350680cc1883005e0b81682003e0740d81a03204c09011),(recBits% 11 0x343a86d0aa1341e82ad45a6b4968aac556aa94c29752ca5544a8750c78cf11e02d85acb51692d0560ab9562aa550a494628a3c8788f0196328648c816e2d85a8ad1562a8538a614a1f03d87a0f21e0340670ca1902f05d0b61642b8560aa0d4198320620bc1702204207c0f01b0340640980f)]
theorem table69_0 : correct roots z69.1 d69_0 k69_0 = true := by decide +kernel
theorem single69_0 : fast roots z69.1 z69.2 d69_0 k69_0 1 = true := by decide +kernel
def q69_0 := quick z69.1 z69.2 d69_0 k69_0 2
theorem step69_0_0 : (pairRows.take 40).all q69_0 = true := by decide +kernel
theorem step69_0_1 : ((pairRows.drop 40).take 40).all q69_0 = true := by decide +kernel
theorem step69_0_2 : (((pairRows.drop 40).drop 40).take 40).all q69_0 = true := by decide +kernel
theorem step69_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q69_0 = true := by decide +kernel
theorem double69_0 : fast roots z69.1 z69.2 d69_0 k69_0 2 = true := by
  change pairRows.all q69_0 = true
  apply joinRows 40 step69_0_0
  apply joinRows 40 step69_0_1
  apply joinRows 40 step69_0_2
  exact step69_0_3
theorem checked69_0 : check roots z69.1 z69.2 d69_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table69_0 single69_0 double69_0
theorem pass69 : certify roots z69.1 z69.2 d69_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked69_0,Bool.and_self]
  · decide +kernel
theorem ready69 : ready (base roots) (OddTwo.Small.colour z69.1) z69.2 := word lab tri pass69
def z70 : ℕ × Shade := ((recBits% 11 0x741681d015061840b80c90920a22422819021822444808911122041c600a114024c4508810c214318520a0128228440540a4128190300380680c), 4)
def d70_0 : Data := ⟨![[(6, 6), (1, 1), (4, 0), (5, 2), (8, 3)], [(8, 5), (7, 8), (6, 1), (4, 7), (3, 0)], [(8, 0), (2, 6), (7, 1), (6, 3), (1, 2)], [(0, 1), (3, 7), (7, 3), (8, 6), (5, 0)]], ![[[48]], [[24], [72], [72, 144]], [[6], [132]], [[33], [40]]]⟩
def k70_0 : Cache := ![(recBits% 11 0x686d0ca1542283d06a0ab5169ad1558aad552a9550a614b295528a254428750ca14f21e23c25b0b596a2d2560ab9562aa524a414728c3d0780ca1923205c0b616a2d0570ac1542a4538a60f81ec3c8780d019c328640bc1742d0580ac1541b0350680c41782e05a0841001e03a0700d0190260480880f),(recBits% 11 0x68750da1942684507a0cb51692d0556aa95429852ea594a289510a1cf21e33c2780b59692b0554aa1492905147a0f11e032c650c91902e05b8b61682b8568ac1562a4540a714c2943d0780d01983285e0b816c2d0590ae1582a8350680cc1903005e0b8168220420800f81e03806c0d0190260440800f),(recBits% 11 0x1a1b43285d09a1141e832d45a6b41562ab552aa14ba94512a21432853c8788f09e02d85a8b49682b0558aa14928e518a28f41e63c4780cc194324640b816e2d85a0ad1582ac550a915029c5287c0f61e83c8780d019c330640ba1702d85a0b215c2b05506a0d01903005e0b81682003c0740e01b0240440800f),(recBits% 11 0x1a1d43285d0aa1341e832d45a2b41562ab550a614ba95528a25442863c6788f09e02d85acb51682b055cab154292520a39461e63c8788cb1902dc5b0b51682b4560ab15429c5307c0f61e83c0680ce198328640bc1742e05b0b41642c05606c0d0190310600bc1102103e0780e01b03404c09011)]
theorem table70_0 : correct roots z70.1 d70_0 k70_0 = true := by decide +kernel
theorem single70_0 : fast roots z70.1 z70.2 d70_0 k70_0 1 = true := by decide +kernel
def q70_0 := quick z70.1 z70.2 d70_0 k70_0 2
theorem step70_0_0 : (pairRows.take 40).all q70_0 = true := by decide +kernel
theorem step70_0_1 : ((pairRows.drop 40).take 40).all q70_0 = true := by decide +kernel
theorem step70_0_2 : (((pairRows.drop 40).drop 40).take 40).all q70_0 = true := by decide +kernel
theorem step70_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q70_0 = true := by decide +kernel
theorem double70_0 : fast roots z70.1 z70.2 d70_0 k70_0 2 = true := by
  change pairRows.all q70_0 = true
  apply joinRows 40 step70_0_0
  apply joinRows 40 step70_0_1
  apply joinRows 40 step70_0_2
  exact step70_0_3
theorem checked70_0 : check roots z70.1 z70.2 d70_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table70_0 single70_0 double70_0
theorem pass70 : certify roots z70.1 z70.2 d70_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked70_0,Bool.and_self]
  · decide +kernel
theorem ready70 : ready (base roots) (OddTwo.Small.colour z70.1) z70.2 := word lab tri pass70
def z71 : ℕ × Shade := ((recBits% 11 0x3a06a0d408650c20330a612c21212414228410392224244c820c31402484508810c214310520a214024045052098128240340640680c), 0)
def d71_0 : Data := ⟨![[(6, 2), (5, 7), (7, 4), (0, 5), (8, 8)], [(5, 3), (1, 4), (8, 1), (6, 5), (3, 8)], [(2, 2), (4, 5), (3, 3), (7, 1), (8, 7)], [(7, 5), (1, 8), (6, 4), (8, 6), (2, 1)]], ![[[129], [257]], [[34], [40]], [[20], [132], [20, 40]], [[6], [68], [68, 144]]]⟩
def k71_0 : Cache := ![(recBits% 11 0xd0da1942e85506a0ab5169ad15a0ab155aa9550a614ba95528a19429e43c6788b616b2d45a4ab9562aa524a39461e63c8780cc196328640b816e2d0570ac1542a4538a50f81ec3c8780d019c330640bc1742e05b0b41642b85606c0d41a0330620bc168220420800f81e03a06c0d0190260440800f),(recBits% 11 0x1a1d43685509a114156a2d35a4b45682ab554aa55429852ea594aa8850ea19429e43c4784b51692d0558aa954292518a28f31e43c4658c91702dc5b0ae1582a4540a714c1ec3d0780d019c330650c81782e85a0b21602b8560aa0d41a0320600bc1702d0440841001e03a0700d81a03204c09011),(recBits% 11 0x686d0ca1742a84507a0d4156a2d25a0ab154aa8530a5544a8750ca14f21e33c4784f016c2d65a4b41582ae558aa94928e518a28f41e63c8780cc1923205c0b716c2d4570ad1582a8548a814e2985287c0f61e0338660bc1702d0590b015c1b0350660c01702d0440841001f03a0700d81a0260480800f),(recBits% 11 0x1a1d43285509a0d4156a2d25a2ab155aaa552a5d4b295512a21439e43c6784f016c2d25a0ab954290518a28f41e63c8780cb194324640b716a2d0570ad1582a4538a614a1f03d8790f019c330650c81742e05a0b21602b8560aa0d81a8340640c41802f05c0b41001e03806c0d0190260480880f)]
theorem table71_0 : correct roots z71.1 d71_0 k71_0 = true := by decide +kernel
theorem single71_0 : fast roots z71.1 z71.2 d71_0 k71_0 1 = true := by decide +kernel
def q71_0 := quick z71.1 z71.2 d71_0 k71_0 2
theorem step71_0_0 : (pairRows.take 40).all q71_0 = true := by decide +kernel
theorem step71_0_1 : ((pairRows.drop 40).take 40).all q71_0 = true := by decide +kernel
theorem step71_0_2 : (((pairRows.drop 40).drop 40).take 40).all q71_0 = true := by decide +kernel
theorem step71_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q71_0 = true := by decide +kernel
theorem double71_0 : fast roots z71.1 z71.2 d71_0 k71_0 2 = true := by
  change pairRows.all q71_0 = true
  apply joinRows 40 step71_0_0
  apply joinRows 40 step71_0_1
  apply joinRows 40 step71_0_2
  exact step71_0_3
theorem checked71_0 : check roots z71.1 z71.2 d71_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table71_0 single71_0 double71_0
theorem pass71 : certify roots z71.1 z71.2 d71_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked71_0,Bool.and_self]
  · decide +kernel
theorem ready71 : ready (base roots) (OddTwo.Small.colour z71.1) z71.2 := word lab tri pass71
def batch : Palette := [z68, z69, z70, z71]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready68
  · exact ready69
  · exact ready70
  · exact ready71
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B68

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B72
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z72 : ℕ × Shade := ((recBits% 11 0x741680a835020540981101d8424248290110a1242248890912222440830c01462444808a10c21431051094124230440520a01302504806c0a00d), 6)
def d72_0 : Data := ⟨![[(1, 5), (4, 0), (7, 4), (6, 8), (8, 2)], [(7, 3), (4, 8), (2, 4), (6, 5), (5, 2)], [(8, 4), (1, 0), (2, 5), (3, 1), (7, 8)], [(6, 2), (8, 1), (0, 3), (5, 7), (3, 5)]], ![[], [[20], [36], [17, 36]], [[6], [6, 24]], [[9]]]⟩
def k72_0 : Cache := ![(recBits% 11 0x686d0ca1741e835055a8b4d682ab552aa14c29752aa5144a8850a790f11e02d85a8b49682b0558aa954292518a28f41e63c8780cc194324640b816e2d85a8b415c2b4558a915029c530a50f81ec3c0670cc1902f05d0b81642c05706c0d41a0330620c01782e05a0881001f03a0700d81a03204808810),(recBits% 11 0x68750da1942e85509a1141e82ad45a6b4955aaa552a614ba95512a2143a863c4784f016c2d45a4b41582aa550a494628a3cc790f0196328640b716a2b4558aa15029c530a50f81ec3c0670c81782e85c0b41642b85506c0d41a0330620c01782e05a0881081e03a0700d0190240440800f),(recBits% 11 0xd0ea1b43284507a0cb4d692d15a0aa954aa852ea554a28850ea14f21e33c4780b616a2d25a0ac1572aa550a494828e5187a0f21e23c0650c91902e05b8b51682b8568ac1522a0538a614a1f03d0790d019c328640bc1742e05a0b21602b05506c0d01903105e0b81682103c0740d0190260480880f),(recBits% 11 0x68750ca15426845055a8b4968ad0556aa954a9852ea594aa94512a21432853c8788f096b2d45a4ac1562aa524a41461e83c8780ca1923205c0b51682b8560ab1542a4530a50f61e83c8780d019c330650bc1742e05b0b41602b05506a0cc1902e05a0881082003e0780e81c03204c09010)]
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
def z73 : ℕ × Shade := ((recBits% 11 0xe82a85506a040981101d8424148088910a20426814c1181242480890a214024044885108188308510941202202b04c0680c81802c0500700d), 3)
def d73_0 : Data := ⟨![[(8, 5), (3, 1), (2, 6), (6, 2), (0, 7)], [(6, 5), (7, 0), (5, 8), (4, 4), (8, 1)], [(5, 7), (8, 2), (4, 8), (7, 6), (1, 4)], [(7, 5), (8, 6), (3, 2), (1, 0), (6, 8)]], ![[[5]], [[48]], [[34], [24, 34], [34, 132]], [[10]]]⟩
def k73_0 : Cache := ![(recBits% 11 0xd0ea1b43285d08a0f4196a2d35a4b45682ab554aa14c29752aa5143a8650a790f09e02d85a8b41582aa550a394628a3d0798f21e23c0660cb1942e05b8b415c2b0558aa15029c530a50f81ec3c0680ca1902f05d0b816c2c0570aa0d81a8340640c01782d04207c0f01c0340480800f),(recBits% 11 0x686d0ca1742a84506a0ab51692d0558aad552a8530a5d4a289510a1d429e43c6784b616b2d45a4ac1562aa524a41471e83c0660cb1922dc5a8b415c2b4558aa1522a0530a50f81e83c8780d0198328640bc1702d8570ac1541b0350660c81882f05c0b41102104007c0f01d03806c0d0130240440800f),(recBits% 11 0x34368650aa1342282ad45a2b41562aa552a614aa94512a1d429e43c4784b616b2d45a4b41572ac554aa14929051ca31451e83cc788cc196328648b816e2d85a8ad1582a4540a714c1f03c8780d019c3205d0b61682c8580ac1541a8330640c01782e05a0841001f03a0700d81a0320440800f),(recBits% 11 0x1a1d43285508a0f4156a2d35a4b45562ab552a5d4b295512a21431e33c4780b59692d055cab1552a851ca31451e83c8788f019832c648b816e2d85a8b415c2ac550a915029c530a50f81ec3c0680ce1943205e0b816c2c8580ae1582a8330640c41802e05a0881001f03c0740e01b03404c0880f)]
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
theorem pass73 : certify roots z73.1 z73.2 d73_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked73_0,Bool.and_self]
  · decide +kernel
theorem ready73 : ready (base roots) (OddTwo.Small.colour z73.1) z73.2 := word lab tri pass73
def z74 : ℕ × Shade := ((recBits% 11 0xe82d0350e1940981101a022414808810921142081cc118130048490112220418610c014224c4408510818830851094124240440540a0130250480680c80d), 3)
def d74_0 : Data := ⟨![[(8, 2), (3, 0), (2, 1), (7, 4), (6, 6)], [(3, 8), (6, 2), (8, 1), (4, 0), (1, 4)], [(0, 6), (1, 8), (5, 4), (7, 2), (8, 0)], [(7, 5), (6, 1), (8, 7), (5, 0), (4, 4)]], ![[[136]], [], [[3], [129]], [[48], [96]]]⟩
def k74_0 : Cache := ![(recBits% 11 0x1a1d4368650ba1342283d065a8b4968ad0558aa14c295528a2543a8650a78cf11e13c05acb51682ae554aa14728c5147a0f31e43c4780cc1963285c0b716a2d0570ad1562a8548a814e2985287b0f41e0340670ca1782e85c0b61682c8580ac1541b0350680c81883005e0b41081f03c0740e01902604808810),(recBits% 11 0x686d0ba1542684506a0ab51692d15a0ab155aa9530a5d4b295528a254428750c790f19e23c05b0b596a2b055cab15429051ca28f41e43c4780cc1963285c0b716c2d4568ab1542a4540a714c2943e07a0f21a0330640b816c2d0590ac1541a8340660c41802f05c0841001f03c0740d81a0320480880f),(recBits% 11 0xd0da1942a84507a0cb51692d15a0ab1552a9550a614b295528a25439e43c6784f016c2d65a8b49682b055cab1552a8524a41461e83cc788f0198324640b816e2d0570ad1542a4540a60f81ec3d0790d0198328640bc1742e05a0b21602b85606c0d41a0320620c01782e0440841001c03606809811),(recBits% 11 0xd0ea1b42e85509a1141969ad25a2ab155aaa530a5d4aa89510a1d431e43c05b0b596a2d0560ab95629051ca28f21e2330650c91902e05b0b51682b8560aa15229c530a50f61e83c8780ce198328640ba16c2d0580ae1541b0350680cc1883005c0b41102104007c0f01d0360680c8130240440800f)]
theorem table74_0 : correct roots z74.1 d74_0 k74_0 = true := by decide +kernel
theorem single74_0 : fast roots z74.1 z74.2 d74_0 k74_0 1 = true := by decide +kernel
def q74_0 := quick z74.1 z74.2 d74_0 k74_0 2
theorem step74_0_0 : (pairRows.take 40).all q74_0 = true := by decide +kernel
theorem step74_0_1 : ((pairRows.drop 40).take 40).all q74_0 = true := by decide +kernel
theorem step74_0_2 : (((pairRows.drop 40).drop 40).take 40).all q74_0 = true := by decide +kernel
theorem step74_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q74_0 = true := by decide +kernel
theorem double74_0 : fast roots z74.1 z74.2 d74_0 k74_0 2 = true := by
  change pairRows.all q74_0 = true
  apply joinRows 40 step74_0_0
  apply joinRows 40 step74_0_1
  apply joinRows 40 step74_0_2
  exact step74_0_3
theorem checked74_0 : check roots z74.1 z74.2 d74_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table74_0 single74_0 double74_0
theorem pass74 : certify roots z74.1 z74.2 d74_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked74_0,Bool.and_self]
  · decide +kernel
theorem ready74 : ready (base roots) (OddTwo.Small.colour z74.1) z74.2 := word lab tri pass74
def z75 : ℕ × Shade := ((recBits% 11 0x741d41a8102a0440680b0118424248290110a204228190292222444488107184300510a11242284488810818c280450520981201a0320540a00e), 7)
def d75_0 : Data := ⟨![[(5, 2), (8, 6), (6, 5), (4, 4), (7, 0)], [(1, 8), (8, 2), (0, 0), (7, 4), (3, 1)], [(5, 3), (2, 5), (4, 6), (6, 2), (8, 1)], [(2, 8), (7, 5), (1, 3), (8, 4), (6, 6)]], ![[[48], [96], [48, 129]], [[3], [10], [10, 129]], [[20], [48], [20, 96]], [[6], [258], [65, 258]]]⟩
def k75_0 : Cache := ![(recBits% 11 0x1a1d43685509a1141e82ad25a2b4155aaa552aa14ba9652aa2143a853c6784b61692d0560ab9552a8524a414628a3d0788cc1963285c0b616a2b8568ac1562a4540a714c1f03d0790f01a0330650c81702d85a0b215c2b03606a0d0198310600b8168220420800f01d03806c0d0190260440800f),(recBits% 11 0x68750da19426845055a8b4968ad0554aa55429852ca5144a8650a790f19e13c05a8b49682b055cab1552a8524a41461e83cc790f11e032c650c91902e05b0b51682b8568ac1562a0530a50f61e83c8670cc1943205e0ba16c2c8580aa0d41a03005c0b41102104007c0e81c03406409810),(recBits% 11 0x34368650aa1141e835055a8b4d68ad0558aad552a9530a594a289510a19429e43c4784b616a2d25a0ac1562a8524a394628a3d0798cc1963245c0b716c2b8568ac1562a0538a60f81ec3c8780ce1902f05d0b61682c8560aa0d81a0330640c41802f05a0881081e03a0700d8130240440800f),(recBits% 11 0xd0ea1542683d06a0ab5169ad25a0ab155aa8530a5d4b28850ea14f19e23c2780b51692d055cab15529051ca30f41e63c8780cb194324640b816c2d4570ad1562a8548a814e2985287c0f61e83c8680ce1983285e0ba16c2d0590b015c2b05506c0d4198320620c01782d04207c0e81c03404c0800f)]
theorem table75_0 : correct roots z75.1 d75_0 k75_0 = true := by decide +kernel
theorem single75_0 : fast roots z75.1 z75.2 d75_0 k75_0 1 = true := by decide +kernel
def q75_0 := quick z75.1 z75.2 d75_0 k75_0 2
theorem step75_0_0 : (pairRows.take 40).all q75_0 = true := by decide +kernel
theorem step75_0_1 : ((pairRows.drop 40).take 40).all q75_0 = true := by decide +kernel
theorem step75_0_2 : (((pairRows.drop 40).drop 40).take 40).all q75_0 = true := by decide +kernel
theorem step75_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q75_0 = true := by decide +kernel
theorem double75_0 : fast roots z75.1 z75.2 d75_0 k75_0 2 = true := by
  change pairRows.all q75_0 = true
  apply joinRows 40 step75_0_0
  apply joinRows 40 step75_0_1
  apply joinRows 40 step75_0_2
  exact step75_0_3
theorem checked75_0 : check roots z75.1 z75.2 d75_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table75_0 single75_0 double75_0
theorem pass75 : certify roots z75.1 z75.2 d75_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked75_0,Bool.and_self]
  · decide +kernel
theorem ready75 : ready (base roots) (OddTwo.Small.colour z75.1) z75.2 := word lab tri pass75
def batch : Palette := [z72, z73, z74, z75]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready72
  · exact ready73
  · exact ready74
  · exact ready75
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B72

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B76
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z76 : ℕ × Shade := ((recBits% 11 0xe81a835021943081101d8530948488d082054086009111320a30860092116218428840c21482885008c114150290500900c80e), 2)
def d76_0 : Data := ⟨![[(7, 5), (8, 7), (1, 3), (6, 0), (5, 6)], [(1, 5), (8, 4), (3, 6), (2, 3), (7, 7)], [(3, 3), (2, 6), (6, 5), (4, 1), (8, 0)], [(4, 8), (7, 0), (6, 7), (8, 6), (0, 5)]], ![[], [[10], [10, 36]], [], [[17], [257]]]⟩
def k76_0 : Cache := ![(recBits% 11 0xd0ea1b42a84d08a0f4156a2d35a4b45562ab554aa54c29752ca5544a8850c788f09e02d85a8b49682b0558aa95429251ca31451e63c8788ca1923205b8b616a2d0568ab1542a0538a50f81ec3d0790f01a0338660c81782d85a0b015c2b05506c0d4190310600bc1702d0440840f81e03a06c0d0190260480800f),(recBits% 11 0x68750da1942684507a0ab4d692d0556aa55429652aa5143a8650a790f19e23c2780b616b2d0560ab1552a8524a414728c5147a0f31e43c4660cb1923205c0b61682b8568ac1562a0538a614a1f03d8790f0198328640bc1742e05b0b21602b05506a0cc1883005c0b41102003e0740d81a03204c09011),(recBits% 11 0x68650ba1542283d06a0ab51692d15a0ab155aaa552a614b294512a2143a863c8784f016c2d65a4ac1572a8524a414628a3d0788f0196328648b816e2d85a0ae15a2b0558aa1522a0538a614a1f03d0790d01983205c0b61682c8570aa0d81a8340660c41782e0440841001e03806c0c8130240440800f),(recBits% 11 0x1a1d43285d0aa0f4196a2d35a4ab155aaa530a5d4b294510a1d429e43c6784f016c2d65a4b41582ae554a414628a3cc790f119832c650c81702dc5b0b51682b8568ac1562a0530a50f81ec3d0790d019c3285e0ba1702b85606c0d4198320600bc1702d0440841001f03c0700d8190240440800f)]
theorem table76_0 : correct roots z76.1 d76_0 k76_0 = true := by decide +kernel
theorem single76_0 : fast roots z76.1 z76.2 d76_0 k76_0 1 = true := by decide +kernel
def q76_0 := quick z76.1 z76.2 d76_0 k76_0 2
theorem step76_0_0 : (pairRows.take 40).all q76_0 = true := by decide +kernel
theorem step76_0_1 : ((pairRows.drop 40).take 40).all q76_0 = true := by decide +kernel
theorem step76_0_2 : (((pairRows.drop 40).drop 40).take 40).all q76_0 = true := by decide +kernel
theorem step76_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q76_0 = true := by decide +kernel
theorem double76_0 : fast roots z76.1 z76.2 d76_0 k76_0 2 = true := by
  change pairRows.all q76_0 = true
  apply joinRows 40 step76_0_0
  apply joinRows 40 step76_0_1
  apply joinRows 40 step76_0_2
  exact step76_0_3
theorem checked76_0 : check roots z76.1 z76.2 d76_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table76_0 single76_0 double76_0
theorem pass76 : certify roots z76.1 z76.2 d76_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked76_0,Bool.and_self]
  · decide +kernel
theorem ready76 : ready (base roots) (OddTwo.Small.colour z76.1) z76.2 := word lab tri pass76
def z77 : ℕ × Shade := ((recBits% 11 0x3a0b40d4186501d85a4242081902a0430048490106208308608c0144280488901141802984a0901142202a0520940d0190300580a80c), 0)
def d77_0 : Data := ⟨![[(7, 3), (8, 5), (0, 4), (1, 2), (3, 8)], [(5, 2), (8, 1), (6, 4), (2, 5), (3, 7)], [(6, 6), (5, 8), (8, 7), (7, 2), (1, 3)], [(4, 6), (2, 2), (8, 3), (6, 7), (7, 5)]], ![[[9], [257]], [[40], [96], [6, 96]], [], []]⟩
def k77_0 : Cache := ![(recBits% 11 0x343a8650aa114156a2d35a2aad552a9530a5d4b295512a21431e43c6788f09e02d65a8b49582ae558aa954292520a28f41e63c8788f0196328640b816e2d85a8ae1562a8548a814c2943d87a0f21e0338660ca1902f05c0b41642c0560680cc1902e05a0881001f03c0740e01a03204c0800f),(recBits% 11 0x343a86d0ca1542684507a0ab5169ad15a0aad552a9550a614b294510a1d432853c878cb59692d0560aa954292518a28f31e43c4650c91702d85a8ae15a2ac548a814e2983d87a0f01a0330650c81782e05b0b41642c0570ac1541a8340660c81802f05c0800f81e03a06c0d0190260480880f),(recBits% 11 0x343685d0aa1342282ad45a4b45682ac554aa55429852ca554a28950ca14f21e33c45acb51692b055cab155292520a39461e83cc780cc196328640b716c2d0568ac1542a4540a714a1f03d87a0f21e0340670cc1902e85c0b61682c0570ac1541a8340660c41782e05a0840f81e03a0700d81a0240440800f),(recBits% 11 0x68750da1742a84d08a0d41569ad25a2aad552a9550a5d4b29450ea19429e43c4784f016c2d25a0ac1562a851ca31451e83c8788cb194324640b816e2d0570ad1582ac550a915029c530a50f81ec3d0790d019c3305d0b816c2c8580ac0d81a8340660c41802f05a0881001e03a0700d8130240440800f)]
theorem table77_0 : correct roots z77.1 d77_0 k77_0 = true := by decide +kernel
theorem single77_0 : fast roots z77.1 z77.2 d77_0 k77_0 1 = true := by decide +kernel
def q77_0 := quick z77.1 z77.2 d77_0 k77_0 2
theorem step77_0_0 : (pairRows.take 40).all q77_0 = true := by decide +kernel
theorem step77_0_1 : ((pairRows.drop 40).take 40).all q77_0 = true := by decide +kernel
theorem step77_0_2 : (((pairRows.drop 40).drop 40).take 40).all q77_0 = true := by decide +kernel
theorem step77_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q77_0 = true := by decide +kernel
theorem double77_0 : fast roots z77.1 z77.2 d77_0 k77_0 2 = true := by
  change pairRows.all q77_0 = true
  apply joinRows 40 step77_0_0
  apply joinRows 40 step77_0_1
  apply joinRows 40 step77_0_2
  exact step77_0_3
theorem checked77_0 : check roots z77.1 z77.2 d77_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table77_0 single77_0 double77_0
theorem pass77 : certify roots z77.1 z77.2 d77_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked77_0,Bool.and_self]
  · decide +kernel
theorem ready77 : ready (base roots) (OddTwo.Small.colour z77.1) z77.2 := word lab tri pass77
def z78 : ℕ × Shade := ((recBits% 11 0x3a0740542a810ce0540981101920222440849029832424808911120c414820c218228849091120224420620c21802884a08e0a00c81802c0500700d), 4)
def d78_0 : Data := ⟨![[(7, 7), (3, 6), (4, 3), (8, 2), (2, 0)], [(1, 8), (5, 5), (8, 0), (7, 6), (6, 1)], [(8, 6), (4, 0), (3, 2), (2, 1), (7, 8)], [(1, 5), (6, 2), (8, 1), (0, 3), (5, 0)]], ![[[20], [24], [20, 136]], [[96]], [[20], [144]], [[33], [34]]]⟩
def k78_0 : Cache := ![(recBits% 11 0x343a8650ba1341e835055a8b4d68aac556aa94ba9652aa2543a863c878cf11e13c05b0b59682ae558aa14929051ca30f41e63c0660cb1943205b8b616a2b8560ab1542a4540a714c2943e07b0ca1902f05d0b61682c8580ac1541b0350680c81802f05a0840f81e03806c0d0190260480880f),(recBits% 11 0x343a86d0ba13422835055a4b45682ac554aa14c29652aa5144a8750ca14f19e22d65a8b49682ac554aa14828e518a28f41e43c0660cb1943205c0b716c2d0570ad1582a0538a50f81ec3d0790f01a0338660ca1902f05d0b816c2c8580ae1581a8340660c41802e05a0881082003e0740e01b03204c08810),(recBits% 11 0x1a1d4368650ba1342283d065a4b4155aa9550a594aa94510a19429e33c4784f016c2d65a4b41582ac554a494828e518a28f41e63c8660cb1923205c0b616a2d0570ad1562a8548a714c2943e07b0f01a03205e0ba1702d0580ae1541b0330640c41802d0440800f81e03a06c0d01902604808810),(recBits% 11 0x343a86d0ba1341a82ad45a6b45682ac556aa954a9852ea594aa94512a1d429e33c4780b616a2d0560ab9562a8524a39451e63c8788f0196328648c816e2d85a8b415a2b0530a50f81ec3d0790f01a0338660c81782e85c0b61642b8560aa0d81a83305e0b81682204007c0e81b03404c08810)]
theorem table78_0 : correct roots z78.1 d78_0 k78_0 = true := by decide +kernel
theorem single78_0 : fast roots z78.1 z78.2 d78_0 k78_0 1 = true := by decide +kernel
def q78_0 := quick z78.1 z78.2 d78_0 k78_0 2
theorem step78_0_0 : (pairRows.take 40).all q78_0 = true := by decide +kernel
theorem step78_0_1 : ((pairRows.drop 40).take 40).all q78_0 = true := by decide +kernel
theorem step78_0_2 : (((pairRows.drop 40).drop 40).take 40).all q78_0 = true := by decide +kernel
theorem step78_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q78_0 = true := by decide +kernel
theorem double78_0 : fast roots z78.1 z78.2 d78_0 k78_0 2 = true := by
  change pairRows.all q78_0 = true
  apply joinRows 40 step78_0_0
  apply joinRows 40 step78_0_1
  apply joinRows 40 step78_0_2
  exact step78_0_3
theorem checked78_0 : check roots z78.1 z78.2 d78_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table78_0 single78_0 double78_0
theorem pass78 : certify roots z78.1 z78.2 d78_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked78_0,Bool.and_self]
  · decide +kernel
theorem ready78 : ready (base roots) (OddTwo.Small.colour z78.1) z78.2 := word lab tri pass78
def z79 : ℕ × Shade := ((recBits% 11 0x740e80a855061943186102a044054868891021240c814c0923224440820c0126228430840c21442804a0921202302804a0900c80f), 2)
def d79_0 : Data := ⟨![[(8, 8), (4, 5), (7, 1), (6, 7), (5, 6)], [(5, 7), (8, 1), (3, 4), (2, 6), (4, 0)], [(2, 1), (0, 7), (1, 6), (8, 4), (6, 3)], [(3, 6), (6, 4), (7, 7), (1, 3), (8, 0)]], ![[[48], [144], [48, 72]], [[40], [48], [48, 132]], [[65], [34, 65], [65, 258]], []]⟩
def k79_0 : Cache := ![(recBits% 11 0xd0ea1b43284d08a0f4196a2d3558aad5429852ea554a28850ca14f11e13c05b0b51692b0558aa14928c514798f0196328648c816e2d85a8ad1582ac550a814e2943e07b0f41e0340670cc1902f05c0b41642c0570aa0d81a8330640c41802f05c0b41102104007c0f01d03806c0d01902604808810),(recBits% 11 0x1a1d4368650aa1342283d055a6b4968ad0558aad54aa8530a554a28950ea19429e43c6788f096c2d65a4b41582ac554aa14929051ca28f31e432c648b816c2d4570ad1562a4540a714c1ec3c8780cc1943205d0b816c2c0560aa0d81a8320620c01702d0440800f81e0360680c8130240440800f),(recBits% 11 0x1a1d42e85509a0f4156a2d35a4b45682ac556aa954aa8530a594aa89510a14f19e23c2780b596a2d25a0ab9562aa520a38f41e63c8788cc196328648c81702dc5b0b515c2ac550a915029c5287c0f61e83c8780ce1983285e0ba1682c8570aa0d81a8330600bc1682204207c0e81c03604c0900f),(recBits% 11 0xd0ca1742a84507a0d4156a2d35a2b41562ab552a614ba94512a21431e43c6788f016c2d65a8ac1572ac550a494828e5147a0f31e43c4780cb1943245c0b716c2d45a0ae1582a8548a814e2985287c0f61e83c8680cc1943205e0b61682c8580ae1541b0340660c41782e0440800f81e03806c0d0190260440800f)]
theorem table79_0 : correct roots z79.1 d79_0 k79_0 = true := by decide +kernel
theorem single79_0 : fast roots z79.1 z79.2 d79_0 k79_0 1 = true := by decide +kernel
def q79_0 := quick z79.1 z79.2 d79_0 k79_0 2
theorem step79_0_0 : (pairRows.take 40).all q79_0 = true := by decide +kernel
theorem step79_0_1 : ((pairRows.drop 40).take 40).all q79_0 = true := by decide +kernel
theorem step79_0_2 : (((pairRows.drop 40).drop 40).take 40).all q79_0 = true := by decide +kernel
theorem step79_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q79_0 = true := by decide +kernel
theorem double79_0 : fast roots z79.1 z79.2 d79_0 k79_0 2 = true := by
  change pairRows.all q79_0 = true
  apply joinRows 40 step79_0_0
  apply joinRows 40 step79_0_1
  apply joinRows 40 step79_0_2
  exact step79_0_3
theorem checked79_0 : check roots z79.1 z79.2 d79_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table79_0 single79_0 double79_0
theorem pass79 : certify roots z79.1 z79.2 d79_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked79_0,Bool.and_self]
  · decide +kernel
theorem ready79 : ready (base roots) (OddTwo.Small.colour z79.1) z79.2 := word lab tri pass79
def batch : Palette := [z76, z77, z78, z79]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready76
  · exact ready77
  · exact ready78
  · exact ready79
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B76
