module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B112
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

def z112 : ℕ × Shade := ((recBits% 11 0xe82d0150aa0c318610260230b48084908a1040c814c11813004889011120c304600a1120228310520a01282484808a0a01302504805c0680c), 1)
def d112_0 : Data := ⟨![[(3, 6), (6, 0), (8, 8), (7, 4), (1, 5)], [(8, 7), (5, 8), (7, 2), (4, 0), (2, 6)], [(3, 8), (7, 3), (0, 5), (8, 4), (5, 6)], [(4, 8), (6, 3), (1, 6), (8, 0), (2, 4)]], ![[[72], [136], [136, 258]], [[132], [33, 132], [48, 132]], [[129], [24, 129]], [[6], [6, 48]]]⟩
def k112_0 : Cache := ![(recBits% 11 0x1a1b42e85509a1141a82ad45a4b45682ac554a614b295528a2543a863c878cf11e02d65a8ac1572ac550a494728a3d0798f21e23c0660cb1943245c0b716c2d45a0ac1562a8548a814e2943e07a0f219c330650c81742e05b0b41642c0570ac1541a8340660c41802f05c0841001e03a0700d0190240440800f),(recBits% 11 0x343a86d0ba1342283d065a8b45682ac552aa14ba95510a19429e43c6788b616b2d45a4b41572aa550a494828e518a28f41e43c0660cb1902dc5b0b415c2b4560aa15229c5287c0f41e43c0660ca1902f05c0b61642b05506c0d41a0330640c41802f05c0800f81e03806c0c8130240440800f),(recBits% 11 0xd0ea1942e85509a0d4156a2d35a4b41562ab554a614ba96528a21429e33c4784f016c2d65a4ac1572ac554aa14928c514798f21e032c650c916e2d85a8b41582ac550a814c2943e07a0f21a0338650c81782e85c0b61682c8580ac1541b0350680cc1883005c0881082003e0780e81c03404c0900f),(recBits% 11 0x68750ba1542683d06a0ab5169ad25a2ab1552a9550a5d4b295528a254428650a790f19e23c05b0b596a2d055cab15429051ca28f41e63c8660cb194324640b716c2d45a0ad1562a8548a714c2943d87a0f219c330650bc1742d8590b015c2b03606a0cc190310600bc1702d03e0780e01b03404c0900f)]
theorem table112_0 : correct roots z112.1 d112_0 k112_0 = true := by decide +kernel
theorem single112_0 : fast roots z112.1 z112.2 d112_0 k112_0 1 = true := by decide +kernel
def q112_0 := quick z112.1 z112.2 d112_0 k112_0 2
theorem step112_0_0 : (pairRows.take 40).all q112_0 = true := by decide +kernel
theorem step112_0_1 : ((pairRows.drop 40).take 40).all q112_0 = true := by decide +kernel
theorem step112_0_2 : (((pairRows.drop 40).drop 40).take 40).all q112_0 = true := by decide +kernel
theorem step112_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q112_0 = true := by decide +kernel
theorem double112_0 : fast roots z112.1 z112.2 d112_0 k112_0 2 = true := by
  change pairRows.all q112_0 = true
  apply joinRows 40 step112_0_0
  apply joinRows 40 step112_0_1
  apply joinRows 40 step112_0_2
  exact step112_0_3
theorem checked112_0 : check roots z112.1 z112.2 d112_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table112_0 single112_0 double112_0
theorem pass112 : certify roots z112.1 z112.2 d112_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked112_0,Bool.and_self]
  · decide +kernel
theorem ready112 : ready (base roots) (OddTwo.Small.colour z112.1) z112.2 := word lab tri pass112
def z113 : ℕ × Shade := ((recBits% 11 0x1d05a02a043180cc25842424828810320540860491121240448888c31442444808a112220430850a41442804a08a0a8140270360580a00c), 0)
def d113_0 : Data := ⟨![[(6, 5), (0, 3), (8, 8), (5, 1), (7, 4)], [(3, 6), (8, 3), (4, 5), (6, 8), (1, 2)], [(8, 7), (3, 3), (2, 4), (1, 6), (7, 8)], [(8, 6), (7, 2), (4, 3), (6, 4), (2, 1)]], ![[[257], [96, 257]], [[10]], [[6], [6, 72]], [[68], [144], [17, 68]]]⟩
def k113_0 : Cache := ![(recBits% 11 0xd0ea1b42e85508a0ab4d692d15a0aa954aa852ea594aa94510a1d429e43c4784b616b2d45a4ac1572ac554a494828e3d0788f0194324640b816c2d0570ac1562a8548a714a1f03d87a0f21e0340670cc1943205d0b816c2d0590b015c2a83606a0d0198310600b41102103e0780e81c03604c0880f),(recBits% 11 0xd0da1942a84d08a0f4156a2d35a2ab155aaa552a614ba9652aa5144a8850ea19429e23c2780b616a2d2560ab15529251ca31451e83c4780cc196328648b816e2d85a0ad1582ac550a915029c5307c0f61e4340670ca1902e85b0b41602b05506a0cc1882f05c0800f81e03a0700d0190240440800f),(recBits% 11 0x68750ca17426845065a4b45682ab554aa14ba95528a2143a863c878cf11e13c05b0b596a2b0554aa14929051ca31451e63c8788f019832c640b816e2d0570ac1562a4538a614a1f03d87a0f01a0338650bc16c2d0590b015c2b05506c0d01903005e0b40f81e03a0700d0190260440800f),(recBits% 11 0x343a86d0ca1742683d065a8b4d55aaa550a5d4b294512a2143a853c8788f016c2d45a4b41562aa524a394628a3d0798f11e0330650c91902dc5a8b415c2b4560ab1542a4540a714c1f03d8790f019c328640bc16c2d0590b01541b0350680cc190310600bc1702d0420800f81e03806c0d0190240440800f)]
theorem table113_0 : correct roots z113.1 d113_0 k113_0 = true := by decide +kernel
theorem single113_0 : fast roots z113.1 z113.2 d113_0 k113_0 1 = true := by decide +kernel
def q113_0 := quick z113.1 z113.2 d113_0 k113_0 2
theorem step113_0_0 : (pairRows.take 40).all q113_0 = true := by decide +kernel
theorem step113_0_1 : ((pairRows.drop 40).take 40).all q113_0 = true := by decide +kernel
theorem step113_0_2 : (((pairRows.drop 40).drop 40).take 40).all q113_0 = true := by decide +kernel
theorem step113_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q113_0 = true := by decide +kernel
theorem double113_0 : fast roots z113.1 z113.2 d113_0 k113_0 2 = true := by
  change pairRows.all q113_0 = true
  apply joinRows 40 step113_0_0
  apply joinRows 40 step113_0_1
  apply joinRows 40 step113_0_2
  exact step113_0_3
theorem checked113_0 : check roots z113.1 z113.2 d113_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table113_0 single113_0 double113_0
theorem pass113 : certify roots z113.1 z113.2 d113_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked113_0,Bool.and_self]
  · decide +kernel
theorem ready113 : ready (base roots) (OddTwo.Small.colour z113.1) z113.2 := word lab tri pass113
def z114 : ℕ × Shade := ((recBits% 11 0x3a06a154086702203405614c258424344484908a054086009112122430860891120228438600a4144280460520a0130240340600a00d), 1)
def d114_0 : Data := ⟨![[(7, 5), (8, 4), (6, 3), (5, 7), (3, 2)], [(7, 0), (5, 5), (8, 7), (6, 2), (1, 6)], [(2, 2), (0, 7), (4, 3), (1, 8), (8, 0)], [(8, 3), (3, 7), (4, 2), (2, 0), (6, 8)]], ![[[136], [36, 136]], [], [[3], [18], [20]], [[20]]]⟩
def k114_0 : Cache := ![(recBits% 11 0x343a86d0ca1542684507a0ab5169ad25a2aad5529852ea594aa89510a18f21e13c05acb49682b055caa149290518a28f41e43c4780ca1923205c0b51682b8560aa15229c530a50f61e83c8780d0198328640bc1742e05b0b41642c0570aa0d4198320600bc170220420800f81d03806c0d0190240440800f),(recBits% 11 0x343685d0aa1141a82ad45a6b4968aac556aa954a9752ca5544a8850ea18f21e23c05a8b49682b0558aa95429251ca30f31e43c0660cb1942e05b8b61682b4560aa1522a0538a50f81ec3d0790f01a0338650c81742e05b0b21602b8560aa0d41a0330640c41802f05a0841001e03a0700d81a0320440800f),(recBits% 11 0x68650ba1542283d055a8b45682ac556aa954aa8530a5d4b295512a21429e43c6788f09e02d85acb51692d0560ab9562aa520a39451e83cc788f0196328648c81702dc5a8ae1582ac550a914e2943e07b0f21e0340670b61682c8580aa0d8198320620c01782d0440800f81d03806c09811),(recBits% 11 0x68750da1942e84d08a0f41969ad15a0ab155aaa550a614b295528a254428750c78cf11e13c05acb51682ac554aa14728c5147a0f31e23c0660ca1902e05b0b515c2b4560ab1542a0538a614a1f03d8780d01902f05b0b41642c0560aa0d81a8340620c01782d0440800f81e03a06c0d0190260480800f)]
theorem table114_0 : correct roots z114.1 d114_0 k114_0 = true := by decide +kernel
theorem single114_0 : fast roots z114.1 z114.2 d114_0 k114_0 1 = true := by decide +kernel
def q114_0 := quick z114.1 z114.2 d114_0 k114_0 2
theorem step114_0_0 : (pairRows.take 40).all q114_0 = true := by decide +kernel
theorem step114_0_1 : ((pairRows.drop 40).take 40).all q114_0 = true := by decide +kernel
theorem step114_0_2 : (((pairRows.drop 40).drop 40).take 40).all q114_0 = true := by decide +kernel
theorem step114_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q114_0 = true := by decide +kernel
theorem double114_0 : fast roots z114.1 z114.2 d114_0 k114_0 2 = true := by
  change pairRows.all q114_0 = true
  apply joinRows 40 step114_0_0
  apply joinRows 40 step114_0_1
  apply joinRows 40 step114_0_2
  exact step114_0_3
theorem checked114_0 : check roots z114.1 z114.2 d114_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table114_0 single114_0 double114_0
theorem pass114 : certify roots z114.1 z114.2 d114_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked114_0,Bool.and_self]
  · decide +kernel
theorem ready114 : ready (base roots) (OddTwo.Small.colour z114.1) z114.2 := word lab tri pass114
def z115 : ℕ × Shade := ((recBits% 11 0x741680a8350219431808c2d2122042284102982302448831041822884408610a210310610c0140250480520941201a0320600b80e), 0)
def d115_0 : Data := ⟨![[(8, 7), (7, 6), (6, 1), (5, 3), (4, 8)], [(8, 8), (2, 2), (1, 3), (0, 6), (6, 7)], [(8, 4), (3, 8), (6, 2), (2, 5), (4, 6)], [(8, 2), (1, 6), (5, 8), (3, 5), (7, 7)]], ![[[96], [24, 96]], [[5], [6], [6, 257]], [[68], [24, 68]], [[10], [10, 33]]]⟩
def k115_0 : Cache := ![(recBits% 11 0x343a86d0ca17426845065a6b49682ac556aa14c296528a254428750a790f016c2d65a4b41582ae554aa149290518a28f21e23c0660ca1923205c0b616a2d0570ab1542a4538a60f61e83c8670ca1902e85c0b61682c0570ac1541b0350680cc1903105e0b8168220420800f81c0360680c8130240440800f),(recBits% 11 0x1a1d43685d09a0f4196a2d35a4b45682ac556aa954aa8530a5d4a28950ea14f11e13c05acb51692d055cab15428e518a28f41e63c8780cc196328648c81702dc5b0b415c2b4558aa14e2985287b0f41e43c0680ce1983205e0ba16c2d0590ae1582a83606a0c81882e05a0840f01d03604c0800f),(recBits% 11 0xd0ea1b43285d09a1141e832d35a4b45562ab554aa14c29652aa5144a8850ca14f19e13c05b0b59682b0554a494628a3cc788f019832c650b816c2d45a0ae15a2b0558aa1522a0538a614a1ec3d0780cc1943205c0b61682c0570ac1541b0350640c41802f05a0881001f03c0740d81902604808810),(recBits% 11 0x68750da1942684507a0cb4d692d15a0aa954aa852ea594aa94510a1d431e43c6780b616a2d25a0ac1572ac554aa14928e518a28f41e63c4660c91902e05b8b51682b8568aa1502985287a0f21e0340670cc1943205e0b81682c8580ae1582a8360680c41782e05a0841001e03a0700d0190260480880f)]
theorem table115_0 : correct roots z115.1 d115_0 k115_0 = true := by decide +kernel
theorem single115_0 : fast roots z115.1 z115.2 d115_0 k115_0 1 = true := by decide +kernel
def q115_0 := quick z115.1 z115.2 d115_0 k115_0 2
theorem step115_0_0 : (pairRows.take 40).all q115_0 = true := by decide +kernel
theorem step115_0_1 : ((pairRows.drop 40).take 40).all q115_0 = true := by decide +kernel
theorem step115_0_2 : (((pairRows.drop 40).drop 40).take 40).all q115_0 = true := by decide +kernel
theorem step115_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q115_0 = true := by decide +kernel
theorem double115_0 : fast roots z115.1 z115.2 d115_0 k115_0 2 = true := by
  change pairRows.all q115_0 = true
  apply joinRows 40 step115_0_0
  apply joinRows 40 step115_0_1
  apply joinRows 40 step115_0_2
  exact step115_0_3
theorem checked115_0 : check roots z115.1 z115.2 d115_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table115_0 single115_0 double115_0
theorem pass115 : certify roots z115.1 z115.2 d115_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked115_0,Bool.and_self]
  · decide +kernel
theorem ready115 : ready (base roots) (OddTwo.Small.colour z115.1) z115.2 := word lab tri pass115
def batch : Palette := [z112, z113, z114, z115]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready112
  · exact ready113
  · exact ready114
  · exact ready115
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B112

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B116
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

def z116 : ℕ × Shade := ((recBits% 11 0xe81a8550218c3081101a02c0461490920a404408490820540860091121240414610c114624845089110184298460540a0130250340640a00f), 1)
def d116_0 : Data := ⟨![[(2, 2), (3, 0), (7, 8), (5, 3), (8, 4)], [(6, 6), (4, 3), (5, 5), (3, 4), (8, 8)], [(7, 6), (0, 5), (1, 3), (6, 8), (8, 0)], [(6, 3), (8, 6), (2, 7), (1, 2), (7, 0)]], ![[[36], [40]], [[40], [48]], [[3], [129], [68, 129]], [[6], [68], [6, 129]]]⟩
def k116_0 : Cache := ![(recBits% 11 0xd0da1942e85508a0f41a82ad45a6b45682ac556aa14c29752aa25432853c8788f09e02d85acb51682b055cab14929051ca30f41e43c4780cc1902d85a8ae1582ac550a914e2943e07b0f41a0338650bc1742e05a0b015c2b05506c0d41a0320620c01782d0440841001f03a0700d81a0260480800f),(recBits% 11 0xd0da1942e85508a0f41a82ad45a6b49682ac554aa55429852ea554a289510a1d429e43c6784b616a2d2560ab9562aa524a414728c3d0798c91902e05a8b415c2b4558aa1522a0530a50f81e83c0670cc1902f05d0b81682c8570aa0d8198320620bc170220420800f81d03806c0d0190240440800f),(recBits% 11 0x1a1b42e85508a0f4156a2d35a4b45562ab554aa54c29752ca25441e43c4784f016c2d45a4b41562aa550a494728a3d0798f21e2330650c91902e05b8b616a2d0570ad1562a8540a714a1f03d87a0f21e0340660ca1902e85b0b41642c0570aa0d81a8320620c01782204207c0e81c0360640980f),(recBits% 11 0xd0ea1942a84d08a0ab4d68ad0556aa954aa852ea554a28850ea18f21e33c4784b616b2d255caa94928e5187a0f31e43c0660cb194324640b816e2d45a0ae1562a8540a714c2943e07a0f21e0340670ca1902e05b0b41642c0570ac1541b0340660c81883005e0b41101e03a0700d0190260440800f)]
theorem table116_0 : correct roots z116.1 d116_0 k116_0 = true := by decide +kernel
theorem single116_0 : fast roots z116.1 z116.2 d116_0 k116_0 1 = true := by decide +kernel
def q116_0 := quick z116.1 z116.2 d116_0 k116_0 2
theorem step116_0_0 : (pairRows.take 40).all q116_0 = true := by decide +kernel
theorem step116_0_1 : ((pairRows.drop 40).take 40).all q116_0 = true := by decide +kernel
theorem step116_0_2 : (((pairRows.drop 40).drop 40).take 40).all q116_0 = true := by decide +kernel
theorem step116_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q116_0 = true := by decide +kernel
theorem double116_0 : fast roots z116.1 z116.2 d116_0 k116_0 2 = true := by
  change pairRows.all q116_0 = true
  apply joinRows 40 step116_0_0
  apply joinRows 40 step116_0_1
  apply joinRows 40 step116_0_2
  exact step116_0_3
theorem checked116_0 : check roots z116.1 z116.2 d116_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table116_0 single116_0 double116_0
theorem pass116 : certify roots z116.1 z116.2 d116_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked116_0,Bool.and_self]
  · decide +kernel
theorem ready116 : ready (base roots) (OddTwo.Small.colour z116.1) z116.2 := word lab tri pass116
def z117 : ℕ × Shade := ((recBits% 11 0x7405418650c605405808c2984b0848490510a20424840c1111220418820c2180288508a01262244408610a18c290440540a01301902c0540a00f), 3)
def d117_0 : Data := ⟨![[(8, 5), (6, 1), (0, 2), (7, 4), (5, 0)], [(2, 1), (8, 0), (3, 2), (6, 6), (7, 8)], [(8, 7), (5, 2), (1, 6), (3, 1), (6, 8)], [(7, 2), (4, 7), (2, 0), (1, 1), (8, 8)]], ![[[65], [96], [129]], [[72], [36, 72], [72, 132]], [[40], [3, 40]], [[6], [18], [6, 24]]]⟩
def k117_0 : Cache := ![(recBits% 11 0x343a8650ba13422832d45a4b45682ac554aa55429852ca55432853c4780b596a2d0560ab9562a8524a40f31e43c4658ca1923205b8b616a2d0568ac1562a8540a614a1f03d87a0f21e0340660ca1902e85c0b61682c8580aa0d81a8340660c41702d0440840f81e03a0700d0190260480800f),(recBits% 11 0x1a1d4368650aa1342283d055a4b45682ab552aa14ba9652aa2143a853c8788f09e02d85a0ac1562aa524a394628a3d0798f21e23c0660cb1923205b8b616a2b8568ac1562a8548a714c2943d8790f01a0338660ca1782e85c0b41642c0570ac0d81a8330640c41802e05a0881081f03a0700d81a0240440800f),(recBits% 11 0x343a86d0ba1342283d065a8b4d68ad0558aa954aa8530a5d4b295528a254428750ca14f19e23c05a8b49682ae558aa95429051ca31451e83cc790f01983285b8b61682b8568aa1522a05287a0f21e0340670cc1943205e0ba16c2d0590ae1582a8360660c81882f05c0b41102103c0740e01b0340480800f),(recBits% 11 0x68650ba1542283d06a0ab5169ad2558aad552a9530a5d4aa89510a18f21e33c4784f016c2d65a4b41582ae554aa14929051ca31451e83cc790f019832c650c816e2d45a0ae1582ac550a915029c530a50f61e83c0680ce1902f05a0b215c2a8360680cc190310600bc1702d04407c0e81c0320440800f)]
theorem table117_0 : correct roots z117.1 d117_0 k117_0 = true := by decide +kernel
theorem single117_0 : fast roots z117.1 z117.2 d117_0 k117_0 1 = true := by decide +kernel
def q117_0 := quick z117.1 z117.2 d117_0 k117_0 2
theorem step117_0_0 : (pairRows.take 40).all q117_0 = true := by decide +kernel
theorem step117_0_1 : ((pairRows.drop 40).take 40).all q117_0 = true := by decide +kernel
theorem step117_0_2 : (((pairRows.drop 40).drop 40).take 40).all q117_0 = true := by decide +kernel
theorem step117_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q117_0 = true := by decide +kernel
theorem double117_0 : fast roots z117.1 z117.2 d117_0 k117_0 2 = true := by
  change pairRows.all q117_0 = true
  apply joinRows 40 step117_0_0
  apply joinRows 40 step117_0_1
  apply joinRows 40 step117_0_2
  exact step117_0_3
theorem checked117_0 : check roots z117.1 z117.2 d117_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table117_0 single117_0 double117_0
theorem pass117 : certify roots z117.1 z117.2 d117_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked117_0,Bool.and_self]
  · decide +kernel
theorem ready117 : ready (base roots) (OddTwo.Small.colour z117.1) z117.2 := word lab tri pass117
def z118 : ℕ × Shade := ((recBits% 11 0x1d0750aa040a8130118530961090110a2042481902982302480898a11242444808a10a210310610a212424046056098128240300580a00d), 1)
def d118_0 : Data := ⟨![[(6, 4), (4, 8), (8, 7), (3, 5), (2, 3)], [(1, 5), (8, 4), (7, 2), (0, 8), (6, 3)], [(8, 2), (4, 7), (3, 4), (7, 0), (5, 5)], [(1, 0), (6, 2), (8, 3), (2, 6), (7, 5)]], ![[[68], [9, 68]], [[3]], [[40], [48]], [[258]]]⟩
def k118_0 : Cache := ![(recBits% 11 0xd0ea1b42e85509a1141a82ad45a6b49682aa552aa14ba9652aa254428750ca14f21e33c4784b616a2d255cab14929051ca30f41e63c8780cc194324640b716a2d0570ad1582ac540a714c2943e07a0f019c330640ba1702d0590b015c1b0340640c41702d0420800f81e0360680c8130240440800f),(recBits% 11 0x1a1d43686509a0f4156a2d35a2b4155aa9550a614ba94512a19429e33c4784f016b2d45a4b41562aa550a394628a3d0798f21e23c0660cb1923205c0b716c2d45a0ae15a2b0538a614a1f03d87a0f21e0340670ca1902e85c0b61642b85506c0d01983105e0b8168220420800f81d03606809810),(recBits% 11 0xd0ea1b43285d09a1141e832d45a4b41562a9550a614aa94512a1d432853c6788f09e02d85acb49682b055cab1552a8524a394628a3c8780cb1922dc5b0b415a2ac550a814e2985287c0f61e0340670cc1782e85c0b41642c05506c0d4198320620c0168220420800f81e03806c0d01902604808810),(recBits% 11 0xd0ea1742684506a0ab4d692d15a0aad54aa852ca554a28750ca14f21e23c05b0b596a2d0560ab154292520a38f41e63c8788cc196328640b816c2d45a0ae15a2b0558a91502985287c0f41e43c0680cc1902f05d0b61642c0570ac1541b0350680cc1883005e0b81682204007c0d81a03204c09011)]
theorem table118_0 : correct roots z118.1 d118_0 k118_0 = true := by decide +kernel
theorem single118_0 : fast roots z118.1 z118.2 d118_0 k118_0 1 = true := by decide +kernel
def q118_0 := quick z118.1 z118.2 d118_0 k118_0 2
theorem step118_0_0 : (pairRows.take 40).all q118_0 = true := by decide +kernel
theorem step118_0_1 : ((pairRows.drop 40).take 40).all q118_0 = true := by decide +kernel
theorem step118_0_2 : (((pairRows.drop 40).drop 40).take 40).all q118_0 = true := by decide +kernel
theorem step118_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q118_0 = true := by decide +kernel
theorem double118_0 : fast roots z118.1 z118.2 d118_0 k118_0 2 = true := by
  change pairRows.all q118_0 = true
  apply joinRows 40 step118_0_0
  apply joinRows 40 step118_0_1
  apply joinRows 40 step118_0_2
  exact step118_0_3
theorem checked118_0 : check roots z118.1 z118.2 d118_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table118_0 single118_0 double118_0
theorem pass118 : certify roots z118.1 z118.2 d118_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked118_0,Bool.and_self]
  · decide +kernel
theorem ready118 : ready (base roots) (OddTwo.Small.colour z118.1) z118.2 := word lab tri pass118
def z119 : ℕ × Shade := ((recBits% 11 0x740d42a810260440661690910a204248450320430260091121224444880c218228849090110218428840c2140228440540a41402403405c0700d), 3)
def d119_0 : Data := ⟨![[(0, 2), (5, 0), (6, 1), (4, 7), (8, 8)], [(5, 8), (3, 5), (2, 2), (8, 1), (7, 7)], [(3, 8), (7, 1), (1, 2), (6, 4), (8, 6)], [(6, 2), (7, 0), (8, 7), (1, 5), (4, 8)]], ![[[33], [65]], [[36]], [[72], [34, 72]], [[18], [18, 68]]]⟩
def k119_0 : Cache := ![(recBits% 11 0x1a1b43285d0aa1141e832d45a4b45682ac556aa954aa8530a5d4b295528a254428750c790f19e02d85acb49682b0554aa1492903d0790f019832c650c81702dc5b0b415c2b4550a914e1f03d0790d01943205e0b81682c8570ac0d81a0330640c41802e0440841001f03c0700d81a02604808810),(recBits% 11 0x68750ca1742a84d07a0d41569ad25a2b4155aaa550a5d4aa94510a1d429e43c6788f096c2d65a8b41572aa550a494828e518a28f41e63c8788cc1963285c0b715c2b0558a814e2983e07b0f01a0328640bc1742e05b0b41642c0570ac1541a8340640c41782d0440840f81e03a0700d0130240440800f),(recBits% 11 0xd0da1742a83d06a0ab51692d0558aad5529752ca5144a8850ea14f21e23c2780b51692b0558aa95429251ca31451e63c8788f0198328648b816e2d85a8b415c2b4550a915029c530a50f81ec3c8680ce1983205e0ba16c2d0590b015c2b05506c0d4198310600bc1101f03c0740e01b0340480800f),(recBits% 11 0xd0ea1742a84d08a0d41569ad25a0ab155aaa550a614ba96528a2543a853c878cf11e12d85acb51692b055caa94929051c798f21e23c0660cb194324640b816c2d45a0ae1582ac550a91502985287b0f41e4338660ca1902e05a0b015c2b05506c0cc190310600bc1702d0440800f81e03806c0d0190260440800f)]
theorem table119_0 : correct roots z119.1 d119_0 k119_0 = true := by decide +kernel
theorem single119_0 : fast roots z119.1 z119.2 d119_0 k119_0 1 = true := by decide +kernel
def q119_0 := quick z119.1 z119.2 d119_0 k119_0 2
theorem step119_0_0 : (pairRows.take 40).all q119_0 = true := by decide +kernel
theorem step119_0_1 : ((pairRows.drop 40).take 40).all q119_0 = true := by decide +kernel
theorem step119_0_2 : (((pairRows.drop 40).drop 40).take 40).all q119_0 = true := by decide +kernel
theorem step119_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q119_0 = true := by decide +kernel
theorem double119_0 : fast roots z119.1 z119.2 d119_0 k119_0 2 = true := by
  change pairRows.all q119_0 = true
  apply joinRows 40 step119_0_0
  apply joinRows 40 step119_0_1
  apply joinRows 40 step119_0_2
  exact step119_0_3
theorem checked119_0 : check roots z119.1 z119.2 d119_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table119_0 single119_0 double119_0
theorem pass119 : certify roots z119.1 z119.2 d119_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked119_0,Bool.and_self]
  · decide +kernel
theorem ready119 : ready (base roots) (OddTwo.Small.colour z119.1) z119.2 := word lab tri pass119
def batch : Palette := [z116, z117, z118, z119]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready116
  · exact ready117
  · exact ready118
  · exact ready119
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B116

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B120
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

def z120 : ℕ × Shade := ((recBits% 11 0x1d03a02a154186702a0430a44488109211420810c01212404188290418430460091116218420600a4140248460540a41281802c0540680c), 0)
def d120_0 : Data := ⟨![[(3, 7), (2, 3), (0, 8), (8, 4), (7, 2)], [(6, 8), (8, 1), (2, 4), (7, 6), (1, 7)], [(4, 8), (8, 2), (6, 5), (5, 6), (3, 4)], [(5, 4), (7, 8), (4, 3), (6, 2), (8, 7)]], ![[[9], [132], [17, 132]], [[6], [132], [96, 132]], [], [[48]]]⟩
def k120_0 : Cache := ![(recBits% 11 0x1a1d43285d0aa1341a82ad35a4b45682ab554aa54ba96510a19429e43c6788f09e02d85acb51582ae558aa1492905187a0f31e43c4660cb1943245b8b61682b8568ab1542a4540a614a1f03d87a0f21a0338660c81742e05b0b41642b05506c0d41a0330600b8110210400780e81c03204c0900f),(recBits% 11 0x34368650aa1342283d055a8b4968ad0558aa954aa852aa5144a8750a790f19e22d85acb51692b055caa94828e518798f21e23c0660cb194324640b816e2d45a0ad1582ac548a814e2985287c0f61e83c0680ce1943205d0b816c2d0590b01582a8340660c81883005e0b81682103c0740d0190240440800f),(recBits% 11 0xd0ea1b42a84d08a0f4156a2d35a4b4555aa9550a614ba9652aa5144a8850ea19429e43c2780b59692d0560ab9552a8524a414628a3d0790f1194324640b816c2d0570ac1562a4530a50f61e83c8680ce1942f05d0b81602b8560680cc1903005e0b41102104007c0f01d0360680c8130240440800f),(recBits% 11 0x1a1b43285d0aa1141e835055a8b4d682ac556aa95429752ca5144a8850ea14f21e23c25b0b49682b0558aa95428e518a28f31e2330658ca1922e05b0b515c2b4560a915029c5307c0f61e43c0680ce1943205e0b61682c8580ac0d81a8340660c81882f05c0b41102104007c0f01d03806c0d0190260480800f)]
theorem table120_0 : correct roots z120.1 d120_0 k120_0 = true := by decide +kernel
theorem single120_0 : fast roots z120.1 z120.2 d120_0 k120_0 1 = true := by decide +kernel
def q120_0 := quick z120.1 z120.2 d120_0 k120_0 2
theorem step120_0_0 : (pairRows.take 40).all q120_0 = true := by decide +kernel
theorem step120_0_1 : ((pairRows.drop 40).take 40).all q120_0 = true := by decide +kernel
theorem step120_0_2 : (((pairRows.drop 40).drop 40).take 40).all q120_0 = true := by decide +kernel
theorem step120_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q120_0 = true := by decide +kernel
theorem double120_0 : fast roots z120.1 z120.2 d120_0 k120_0 2 = true := by
  change pairRows.all q120_0 = true
  apply joinRows 40 step120_0_0
  apply joinRows 40 step120_0_1
  apply joinRows 40 step120_0_2
  exact step120_0_3
theorem checked120_0 : check roots z120.1 z120.2 d120_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table120_0 single120_0 double120_0
theorem pass120 : certify roots z120.1 z120.2 d120_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked120_0,Bool.and_self]
  · decide +kernel
theorem ready120 : ready (base roots) (OddTwo.Small.colour z120.1) z120.2 := word lab tri pass120
def z121 : ℕ × Shade := ((recBits% 11 0x3a07404328630c20540980d0118424248290111a12420814c11812444808890718430050892116210310610a61282284404c0640c01602a0380680c), 5)
def d121_0 : Data := ⟨![[(6, 3), (0, 0), (2, 1), (7, 6), (8, 4)], [(8, 2), (3, 3), (7, 0), (4, 1), (5, 7)], [(4, 2), (8, 8), (5, 0), (3, 1), (6, 4)], [(8, 1), (7, 4), (2, 0), (1, 2), (6, 7)]], ![[[5]], [[40], [144], [40, 144]], [[40], [40, 65]], [[68]]]⟩
def k121_0 : Cache := ![(recBits% 11 0xd0ca1742a84507a0ab51692d15a0ab1552a9550a614aa94512a1d429e43c4784b616b2d45a4ac1572aa524a41471e83cc790f11e0330658ca1923205b8b51682b8568ac1562a8548a814a1f03d0790f01a0338650c81742e05b0b41642c05706c0d41a0320600bc1682204207c0e8190260480880f),(recBits% 11 0x343a86d0ca1742684507a0cb45682ac556aa14c29752aa5144a8850c78cf11e13c05b0b596a2d0560ab9562aa524a414728c514790f11e032c650b716c2d45a0ad1582ac550a714c2943e07a0f01a0330650c81782e05b0b41642b85506c0d4190310600bc168220420800f01d03806c0d0190240440800f),(recBits% 11 0x1a1d4368650aa1342283d055a8b4d692d1558aa95429852ea594aa94512a2143a863c6784f016a2d25a0ab9562aa520a39451e83cc788cc1922dc5a8b415c2b4550a914c2943e07a0f21a0338660ba1702d8590b015c2b0360660c81782e05a0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0x1a1d43285d09a1141e832d35a4b41562ab554aa14c297528a2543a853c6788f09e02d65a8b49682aa550a414728c5147a0f31e43c4780cc194324640b816e2d0570ac1562a8548a814e2983e07b0f41e43c0680ce1943205e0b81682c8580ae1582a8360660c81883005e0b41101f03c0740e01a0320440800f)]
theorem table121_0 : correct roots z121.1 d121_0 k121_0 = true := by decide +kernel
theorem single121_0 : fast roots z121.1 z121.2 d121_0 k121_0 1 = true := by decide +kernel
def q121_0 := quick z121.1 z121.2 d121_0 k121_0 2
theorem step121_0_0 : (pairRows.take 40).all q121_0 = true := by decide +kernel
theorem step121_0_1 : ((pairRows.drop 40).take 40).all q121_0 = true := by decide +kernel
theorem step121_0_2 : (((pairRows.drop 40).drop 40).take 40).all q121_0 = true := by decide +kernel
theorem step121_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q121_0 = true := by decide +kernel
theorem double121_0 : fast roots z121.1 z121.2 d121_0 k121_0 2 = true := by
  change pairRows.all q121_0 = true
  apply joinRows 40 step121_0_0
  apply joinRows 40 step121_0_1
  apply joinRows 40 step121_0_2
  exact step121_0_3
theorem checked121_0 : check roots z121.1 z121.2 d121_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table121_0 single121_0 double121_0
theorem pass121 : certify roots z121.1 z121.2 d121_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked121_0,Bool.and_self]
  · decide +kernel
theorem ready121 : ready (base roots) (OddTwo.Small.colour z121.1) z121.2 := word lab tri pass121
def z122 : ℕ × Shade := ((recBits% 11 0xe81d0150a1840a81101a02c04614c2584243424845021802444808891020e308600a3122218428620c21802504908a0a41301b02c0500680c), 5)
def d122_0 : Data := ⟨![[(2, 4), (6, 2), (0, 0), (8, 6), (4, 1)], [(2, 7), (1, 1), (8, 2), (6, 0), (7, 4)], [(8, 0), (5, 4), (4, 3), (3, 6), (7, 2)], [(6, 6), (8, 8), (1, 4), (3, 3), (5, 7)]], ![[[17], [20], [17, 132]], [], [[136]], [[40], [18, 40]]]⟩
def k122_0 : Cache := ![(recBits% 11 0x68750ca1742a84d06a0ab4d692d15a0ab155aa9550a614b295510a19429e33c4780b616b2d45a0ac1572ac524a41451e63c8788f019832c650c91902e05b8b615c2b4558aa1522985287b0f41e43c0670ca1702d85a0b01541b0350680c81883005c0881082003e0740e01a0260480800f),(recBits% 11 0x343a86d0aa13422832d35a4b45682aa552aa14ba9652aa2143a853c8788f016c2d45a4b41582ac554a494728c5147a0f31e43c4780cc196328648c81702dc5a8ae1582a8548a814e2985287c0f61e83c8680cc1942f05d0b81682c8580ac1541b0350640c01782e05a0881082003a0700d81a0260480880f),(recBits% 11 0x1a1d4368650ba1342283d065a6b45682aa552a594aa94510a1d432853c878cf11e02d85a8b49682b055caa954292520a394628a3d0798f0198328640b716c2d0570ad1582a4538a50f81e43c0680ce1942f05b0b41602b0550680cc1903105e0b41102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x1a1d43685508a0f4156a2d35a4b41562aa552aa14c29752ca5544a8850ea19429e33c4784b616a2d2560ab155292520a38f31e43c4780ca1902dc5b0b51682b4558aa15029c5307a0f21e0340670cc1943205e0ba16c2c8580ae1582a8360660c81882e05a0881081e03a0700d81a03204c0800f)]
theorem table122_0 : correct roots z122.1 d122_0 k122_0 = true := by decide +kernel
theorem single122_0 : fast roots z122.1 z122.2 d122_0 k122_0 1 = true := by decide +kernel
def q122_0 := quick z122.1 z122.2 d122_0 k122_0 2
theorem step122_0_0 : (pairRows.take 40).all q122_0 = true := by decide +kernel
theorem step122_0_1 : ((pairRows.drop 40).take 40).all q122_0 = true := by decide +kernel
theorem step122_0_2 : (((pairRows.drop 40).drop 40).take 40).all q122_0 = true := by decide +kernel
theorem step122_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q122_0 = true := by decide +kernel
theorem double122_0 : fast roots z122.1 z122.2 d122_0 k122_0 2 = true := by
  change pairRows.all q122_0 = true
  apply joinRows 40 step122_0_0
  apply joinRows 40 step122_0_1
  apply joinRows 40 step122_0_2
  exact step122_0_3
theorem checked122_0 : check roots z122.1 z122.2 d122_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table122_0 single122_0 double122_0
theorem pass122 : certify roots z122.1 z122.2 d122_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked122_0,Bool.and_self]
  · decide +kernel
theorem ready122 : ready (base roots) (OddTwo.Small.colour z122.1) z122.2 := word lab tri pass122
def z123 : ℕ × Shade := ((recBits% 11 0x6a143186102203405614c25842424808850920540860091120222304600a214224c450850a01242382b0480680c81602a0500700c), 1)
def d123_0 : Data := ⟨![[(4, 6), (5, 7), (2, 0), (8, 2), (7, 8)], [(8, 5), (4, 7), (6, 8), (7, 6), (1, 0)], [(3, 4), (2, 5), (8, 7), (6, 6), (1, 3)], [(0, 4), (8, 8), (5, 5), (6, 3), (3, 7)]], ![[[36], [18, 36], [36, 257]], [[144], [10, 144], [65, 144]], [[6], [72]], [[72], [17, 72], [72, 257]]]⟩
def k123_0 : Cache := ![(recBits% 11 0x343a8650ba1542683d065a6b4968aaa552aa14ba95528a2143a8650a790f19e23c05b0b596a2d25a0ac1552a8524a414628a3d0798f219832c650b71682b8568ac1542a4538a50f81ec3c8680ce1942f05c0b61602b85606a0d0198320620c01782e05a0881081f03a0700c8130240440800f),(recBits% 11 0x686d0ca1742683d065a8b49562aa552aa14c29652aa5144a8750ca14f21e33c2780b616b2d2560ab9552a8520a31451e83cc790f0198328648c81702dc5a8b415a2b0558aa1522a0538a614a1ec3d0780d019c330640ba1702d0590b01541a8330640c41802f05c0b41001f03c0740e01b03204808810),(recBits% 11 0xd0da1742a84d06a0ab5169ad25a0ab155aaa552a614ba96510a1d432853c8788f09e02d85a8ac1562a8524a394628a3cc790f11e0330650c91702dc5b0b415a2b0558a915029c530a50f81ec3d0790d019c330640ba1702d85a0b21602b8560aa0d41a0330620c01782e0400780e81c0320480880f),(recBits% 11 0x343a86d0ca15426845075a8b4d68ad0556aa954aa8530a5d4b295512a1d431e43c2780b49682b0558aa95429251ca30f41e23c0658c91902e05b8b415c2b4558a91502983d87a0f21e0340670cc1943205e0ba1702d85a0b21602b8350680c81802f05c0881082003e0780e01b03404c09010)]
theorem table123_0 : correct roots z123.1 d123_0 k123_0 = true := by decide +kernel
theorem single123_0 : fast roots z123.1 z123.2 d123_0 k123_0 1 = true := by decide +kernel
def q123_0 := quick z123.1 z123.2 d123_0 k123_0 2
theorem step123_0_0 : (pairRows.take 40).all q123_0 = true := by decide +kernel
theorem step123_0_1 : ((pairRows.drop 40).take 40).all q123_0 = true := by decide +kernel
theorem step123_0_2 : (((pairRows.drop 40).drop 40).take 40).all q123_0 = true := by decide +kernel
theorem step123_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q123_0 = true := by decide +kernel
theorem double123_0 : fast roots z123.1 z123.2 d123_0 k123_0 2 = true := by
  change pairRows.all q123_0 = true
  apply joinRows 40 step123_0_0
  apply joinRows 40 step123_0_1
  apply joinRows 40 step123_0_2
  exact step123_0_3
theorem checked123_0 : check roots z123.1 z123.2 d123_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table123_0 single123_0 double123_0
theorem pass123 : certify roots z123.1 z123.2 d123_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked123_0,Bool.and_self]
  · decide +kernel
theorem ready123 : ready (base roots) (OddTwo.Small.colour z123.1) z123.2 := word lab tri pass123
def batch : Palette := [z120, z121, z122, z123]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready120
  · exact ready121
  · exact ready122
  · exact ready123
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B120

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B124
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

def z124 : ℕ × Shade := ((recBits% 11 0x3a0ea143286102a04c054829011122144084908a063026009091320c414820c218028049091120224430850c41842884a0921202202a04a0900c00f), 2)
def d124_0 : Data := ⟨![[(8, 3), (6, 1), (7, 5), (2, 4), (3, 0)], [(5, 4), (1, 3), (7, 1), (8, 0), (0, 5)], [(3, 8), (8, 7), (6, 5), (2, 3), (4, 0)], [(6, 6), (5, 0), (8, 1), (4, 8), (1, 5)]], ![[], [[129], [129, 258]], [[68], [18, 68]], [[48], [258], [48, 258]]]⟩
def k124_0 : Cache := ![(recBits% 11 0x1a1d4368650ba1342283d065a8b4d68aab552aa14c295528a25432853c878cf116b2d45a0ac1562a8524a414728a3d0798f11e032c650c81702d85a8b415c2b4560ab1542a4540a714c2943d87a0f21e0340660ca1902f05d0b816c2d0590b015c2a8340660c81802f05c0881001e0360680c8130240440800f),(recBits% 11 0x1a1d43285507a0d4156a2d35a0ab155aa9550a614ba95528a21431e43c6788b616b2d45a4b41582ae558aa95429051ca31451e63c8788cc1963245c0b716c2d4570ad1582a0538a60f81ec3d0790f01a0338660ca1902f05d0b81682c0560aa0d81a8340600bc168220420780d81a0320480880f),(recBits% 11 0xd0ea1b43285509a1141e82ad25a2b41562ab554a614b295528a254428750ca14f21e13c05b0b59692b0554a494828a3cc788f019832c650c91702d85a0ae15a2b0558aa1522a0538a614a1ec3d0790cc1943205d0b81682c0570ac1541b0350680cc1882f05c0881001f03c06c0d01902604808810),(recBits% 11 0xd0da1742684506a0ab51692d15a0ab155aaa552aa14c29752ca5544a8850ea19429e43c6788b616b2d45a4ac1562aa524a414728c3c8780cc1963205c0b716c2d0568ac1542a4540a70f81e83c8680cc1943205c0b61682c8560aa0d41a0330640c41802f05c0b41081f03c0740e01b0320440800f)]
theorem table124_0 : correct roots z124.1 d124_0 k124_0 = true := by decide +kernel
theorem single124_0 : fast roots z124.1 z124.2 d124_0 k124_0 1 = true := by decide +kernel
def q124_0 := quick z124.1 z124.2 d124_0 k124_0 2
theorem step124_0_0 : (pairRows.take 40).all q124_0 = true := by decide +kernel
theorem step124_0_1 : ((pairRows.drop 40).take 40).all q124_0 = true := by decide +kernel
theorem step124_0_2 : (((pairRows.drop 40).drop 40).take 40).all q124_0 = true := by decide +kernel
theorem step124_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q124_0 = true := by decide +kernel
theorem double124_0 : fast roots z124.1 z124.2 d124_0 k124_0 2 = true := by
  change pairRows.all q124_0 = true
  apply joinRows 40 step124_0_0
  apply joinRows 40 step124_0_1
  apply joinRows 40 step124_0_2
  exact step124_0_3
theorem checked124_0 : check roots z124.1 z124.2 d124_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table124_0 single124_0 double124_0
theorem pass124 : certify roots z124.1 z124.2 d124_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked124_0,Bool.and_self]
  · decide +kernel
theorem ready124 : ready (base roots) (OddTwo.Small.colour z124.1) z124.2 := word lab tri pass124
def z125 : ℕ × Shade := ((recBits% 11 0x3a0aa0c328630c205c04614c2121a2142081902980244484898c21802845009212221c28850094124230450880a01301a02c0500680c), 1)
def d125_0 : Data := ⟨![[(8, 0), (6, 7), (1, 2), (7, 3), (3, 8)], [(7, 0), (5, 2), (1, 7), (8, 6), (6, 3)], [(0, 2), (2, 0), (5, 7), (8, 5), (6, 4)], [(3, 5), (8, 3), (2, 2), (4, 4), (7, 7)]], ![[[136], [258], [65, 136]], [[34], [34, 72]], [[5], [65], [48, 65]], [[20], [136], [20, 136]]]⟩
def k125_0 : Cache := ![(recBits% 11 0x686d0ba1342283d065a4b45682a9550a614b295528a2543a8650a790f19e23c05acb51682ae558aa14929051c7a0f31e43c4780ca1923205c0b716c2d45a0ae15a2ac540a714c2943d87a0f21a0330650c81782e85b0b41642c0570aa0d4198320600bc1702d0440840f81e03a0700d81a03204c0800f),(recBits% 11 0x68750ba1542683d06a0ab5169ad25a2ab155aaa530a5d4b295512a1d431e33c4780b51692d055cab1552a8520a39461e83cc790f0196328640b816c2d0570ad1522a0538a50f81ec3d0790ce198328640bc16c2d0590b01582a83606a0cc190310600bc1702d0440840f81e03a0700d81a0320480800f),(recBits% 11 0xd0ea1942e85509a0f4196a2d35a4b45682ac556aa954a9852ea594a289510a1d431e33c2780b596a2d25a0ab9562a8520a38f41e23c0660cb1923205c0b71682b8568aa1522a05307c0f61e83c0680ce1983205e0ba1702d85a0b21602b03606a0d0198320600bc170210400780e81b02604808810),(recBits% 11 0x343a86d0ca1542684507a0ab4968ad0556aa54ba95528a2143a8650a790f19e23c2780b616b2d45a4ac1572aa550a494828e518a28f41e43c4660cb1942e05b8b51682b8568ac1562a8548a814e2985287c0f41e4340640bc1702d85a0ae1582a83606a0d01983105e0b81101f03c0740e01a0260480880f)]
theorem table125_0 : correct roots z125.1 d125_0 k125_0 = true := by decide +kernel
theorem single125_0 : fast roots z125.1 z125.2 d125_0 k125_0 1 = true := by decide +kernel
def q125_0 := quick z125.1 z125.2 d125_0 k125_0 2
theorem step125_0_0 : (pairRows.take 40).all q125_0 = true := by decide +kernel
theorem step125_0_1 : ((pairRows.drop 40).take 40).all q125_0 = true := by decide +kernel
theorem step125_0_2 : (((pairRows.drop 40).drop 40).take 40).all q125_0 = true := by decide +kernel
theorem step125_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q125_0 = true := by decide +kernel
theorem double125_0 : fast roots z125.1 z125.2 d125_0 k125_0 2 = true := by
  change pairRows.all q125_0 = true
  apply joinRows 40 step125_0_0
  apply joinRows 40 step125_0_1
  apply joinRows 40 step125_0_2
  exact step125_0_3
theorem checked125_0 : check roots z125.1 z125.2 d125_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table125_0 single125_0 double125_0
theorem pass125 : certify roots z125.1 z125.2 d125_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked125_0,Bool.and_self]
  · decide +kernel
theorem ready125 : ready (base roots) (OddTwo.Small.colour z125.1) z125.2 := word lab tri pass125
def z126 : ℕ × Shade := ((recBits% 11 0x741542a8102a04c04612c212022244284d0298024244888906182300510a01242444808b10c214310610c01482382804a0900c8160280380680c), 1)
def d126_0 : Data := ⟨![[(1, 5), (2, 3), (7, 0), (6, 8), (8, 2)], [(4, 6), (5, 0), (8, 3), (3, 8), (6, 7)], [(8, 7), (1, 4), (6, 0), (4, 2), (7, 5)], [(0, 0), (8, 8), (7, 7), (3, 4), (5, 2)]], ![[[6], [132], [132, 258]], [[24], [48], [48, 72]], [[18]], [[129]]]⟩
def k126_0 : Cache := ![(recBits% 11 0x34368650ba1141e835055a8b4d68ad0558aad54aa8530a514428650a790f11e13c05a8b49682b0558aa14928e518a28f41e63c8780cc196328648b816e2d85a0ae1582ac548a814e2985287c0f61e83c8780d019c330640bc1742d8590ae1582a83606a0d0198310600bc168210400740e01b02604808810),(recBits% 11 0x343a86d0ba13422835055a8b4d692d1558aa954a9852ca554a289510a1d432853c6788f016a2d25a0ab9562aa520a394628a3d0798cc1943205b8b61682b8560aa1522a05387a0f21a0338660ca1782e85c0b215c2b0360680cc1903105c0b41102104007c0f01d03806c0d0190240440800f),(recBits% 11 0x343a86d0ca1342283d065a4b45682ab554aa55429752ca554a28750ca14f21e33c2780b61692d0560ab9552a8524a41451e83c8788f0196328648c81702dc5b0b515c2b4560aa1522a0538a614a1f03d0790d01983205e0b41642b8560aa0d81a8340640c41802f05c0b41102003c0700d81a03204c09011),(recBits% 11 0x68750da1942a84d08a0eb5169ad15a0ab154aa8530a5d4a28850c78cf11e13c05a8b49682b055cab1552a8524a39461e63c8788f0194324640b716a2d0568ac1542a0538a60f81e43c0680cc1943205e0ba1702d8590b015c1b0340660c81882f05c0841001f03c0740e01b03404c09010)]
theorem table126_0 : correct roots z126.1 d126_0 k126_0 = true := by decide +kernel
theorem single126_0 : fast roots z126.1 z126.2 d126_0 k126_0 1 = true := by decide +kernel
def q126_0 := quick z126.1 z126.2 d126_0 k126_0 2
theorem step126_0_0 : (pairRows.take 40).all q126_0 = true := by decide +kernel
theorem step126_0_1 : ((pairRows.drop 40).take 40).all q126_0 = true := by decide +kernel
theorem step126_0_2 : (((pairRows.drop 40).drop 40).take 40).all q126_0 = true := by decide +kernel
theorem step126_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q126_0 = true := by decide +kernel
theorem double126_0 : fast roots z126.1 z126.2 d126_0 k126_0 2 = true := by
  change pairRows.all q126_0 = true
  apply joinRows 40 step126_0_0
  apply joinRows 40 step126_0_1
  apply joinRows 40 step126_0_2
  exact step126_0_3
theorem checked126_0 : check roots z126.1 z126.2 d126_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table126_0 single126_0 double126_0
theorem pass126 : certify roots z126.1 z126.2 d126_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked126_0,Bool.and_self]
  · decide +kernel
theorem ready126 : ready (base roots) (OddTwo.Small.colour z126.1) z126.2 := word lab tri pass126
def z127 : ℕ × Shade := ((recBits% 11 0x1d0750a1943081502584a4248290110a204084889091320c410608c01402484888a10c21442050094120230450540a4140250320600b00f), 0)
def d127_0 : Data := ⟨![[(3, 4), (2, 7), (8, 1), (6, 3), (4, 2)], [(5, 2), (8, 3), (7, 6), (6, 7), (4, 8)], [(3, 8), (7, 5), (6, 1), (2, 2), (8, 7)], [(5, 5), (0, 3), (1, 1), (7, 4), (8, 2)]], ![[[20], [20, 72], [20, 136]], [[48], [144], [48, 72]], [[68], [68, 144]], [[34], [129], [9, 34]]]⟩
def k127_0 : Cache := ![(recBits% 11 0x1a1d43685d0aa13422835055a6b49682ac554aa54c29752ca5144a8850ca14f21e23c2780b616a2d2560ab15429251ca31451e43c4780cc1963245c0b716c2d0570ad1582ac548a814e2943d87a0f219c3205d0b816c2d0580ae1582a83606a0d01802f05c0881001e03a0700d8130240440800f),(recBits% 11 0xd0ea1b42a84d08a0f41568ad0558aad5429852ea554a289510a19429e43c4784b61692d0558aa95429251ca31451e63c8660cb1943245c0b716a2b8568ac1562a4538a60f61e83c8780ce198328640ba1702d85a0b01582a8360680cc190310600bc170220420800f01d03806c0d0190240440800f),(recBits% 11 0x34368650ba1542283d06a0ab4d692d0558aad5529852ca5144a8850a790f19e13c05b0b59692b0554a494828a3d0798f21e23c0660cb1922e05b0b51682b8568ac1562a8540a714c2943e07b0f41e4340650c81782e85c0b41642c0570ac1541a8340660c41782e0440800f81e03a06c0d01902604808810),(recBits% 11 0x343685d0aa1141e82ad45a4b45682ac554aa14c29652aa5144a853c878cf11e12d85acb51692d0560ab9562aa550a494828e3d0798f219832c648b816e2d85a8ae1562a4540a70f81ec3d0790f01a0338650c81782e85b0b21602b85506c0d4198320600bc168220420780e81b03204c0900f)]
theorem table127_0 : correct roots z127.1 d127_0 k127_0 = true := by decide +kernel
theorem single127_0 : fast roots z127.1 z127.2 d127_0 k127_0 1 = true := by decide +kernel
def q127_0 := quick z127.1 z127.2 d127_0 k127_0 2
theorem step127_0_0 : (pairRows.take 40).all q127_0 = true := by decide +kernel
theorem step127_0_1 : ((pairRows.drop 40).take 40).all q127_0 = true := by decide +kernel
theorem step127_0_2 : (((pairRows.drop 40).drop 40).take 40).all q127_0 = true := by decide +kernel
theorem step127_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q127_0 = true := by decide +kernel
theorem double127_0 : fast roots z127.1 z127.2 d127_0 k127_0 2 = true := by
  change pairRows.all q127_0 = true
  apply joinRows 40 step127_0_0
  apply joinRows 40 step127_0_1
  apply joinRows 40 step127_0_2
  exact step127_0_3
theorem checked127_0 : check roots z127.1 z127.2 d127_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table127_0 single127_0 double127_0
theorem pass127 : certify roots z127.1 z127.2 d127_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked127_0,Bool.and_self]
  · decide +kernel
theorem ready127 : ready (base roots) (OddTwo.Small.colour z127.1) z127.2 := word lab tri pass127
def batch : Palette := [z124, z125, z126, z127]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready124
  · exact ready125
  · exact ready126
  · exact ready127
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B124
