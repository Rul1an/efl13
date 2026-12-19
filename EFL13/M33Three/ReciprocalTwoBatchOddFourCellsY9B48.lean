module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B48
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [224, 292, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z48 : ℕ × Shade := ((recBits% 11 0x39072052092524603b8270088d08a0a40850c8910920c414600a21422804488810c188290510a01282482a0500940d8150280380680c), 4)
def d48_0 : Data := ⟨![[(0, 5), (5, 0), (6, 7), (2, 1), (8, 2)], [(3, 6), (4, 5), (8, 7), (7, 0), (5, 2)], [(6, 0), (3, 3), (4, 2), (7, 6), (2, 5)], [(7, 7), (8, 5), (5, 8), (6, 3), (1, 1)]], ![[], [[40], [17, 40]], [[12], [132], [12, 18]], [[34]]]⟩
def k48_0 : Cache := ![(recBits% 11 0x1a1b43285508a0f419562ab554aa55429652aa514728d518a2d4528950ea18ca193322640ac1552a8534a594a292520a30f41e43c0660cb1902b8568ac1542a4540a70f81ec3d0790f01a0328640bc1742e05b0b41642c0570800f81e03606a0d01983005e0b81102003e0780e81b03404c09010),(recBits% 11 0x68750ba1542684506a0aab1552a952ca554a28e518a2d4528950ea1942994326648c81582ae558aa95429a530a594a292520a39461e63c8780cb1922b4560ab1542a0538a614a1f03d87a0d019c3205e0ba1702c8570aa1001f03d06c0d41a03005e0b81102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x343a86d0ca1742684507a0d415562aa550a554a28e518a2d4528950ea1942994326644ab9562aa538a694b29251ca30f41e63c4780cc196328640ae15a2b0550a915029c530a50f81ec3c0670ca1902f05b0b41642c05607e0f81a8340640c41802d0420800f81e03806c0c8130240440800f),(recBits% 11 0x686d0ca1542684505558aad54a9852ea594aa8d518a2d4428750c650c89902b0558aa95429852ca514928e518a28f31e23c0660cb1922ac550a91502985287c0f61e83c8780d019c330650ba1702d85a0b21602b8560aa1001f83e07a0f01a8340640c41802f05c0b41081f03c0740d81a03204808810)]
theorem table48_0 : correct roots z48.1 d48_0 k48_0 = true := by decide +kernel
theorem single48_0 : fast roots z48.1 z48.2 d48_0 k48_0 1 = true := by decide +kernel
def q48_0 := quick z48.1 z48.2 d48_0 k48_0 2
theorem step48_0_0 : (pairRows.take 40).all q48_0 = true := by decide +kernel
theorem step48_0_1 : ((pairRows.drop 40).take 40).all q48_0 = true := by decide +kernel
theorem step48_0_2 : (((pairRows.drop 40).drop 40).take 40).all q48_0 = true := by decide +kernel
theorem step48_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q48_0 = true := by decide +kernel
theorem double48_0 : fast roots z48.1 z48.2 d48_0 k48_0 2 = true := by
  change pairRows.all q48_0 = true
  apply joinRows 40 step48_0_0
  apply joinRows 40 step48_0_1
  apply joinRows 40 step48_0_2
  exact step48_0_3
theorem checked48_0 : check roots z48.1 z48.2 d48_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table48_0 single48_0 double48_0
theorem pass48 : certify roots z48.1 z48.2 d48_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked48_0,Bool.and_self]
  · decide +kernel
theorem ready48 : ready (base roots) (OddTwo.Small.colour z48.1) z48.2 := word lab tri pass48
def z49 : ℕ × Shade := ((recBits% 11 0xd2192102a04c0880d011c1a2244288108a0a40c814a1141280420829041842885008610a210300520a2124240450620c0150290340600b00f), 0)
def d49_0 : Data := ⟨![[(8, 3), (1, 2), (5, 6), (3, 8), (6, 4)], [(4, 5), (5, 3), (7, 1), (2, 7), (8, 4)], [(0, 1), (8, 8), (7, 5), (5, 2), (6, 6)], [(6, 5), (8, 6), (4, 8), (7, 3), (3, 4)]], ![[[10], [10, 65]], [[48], [48, 132], [48, 136]], [[129], [257]], []]⟩
def k49_0 : Cache := ![(recBits% 11 0x1a1d43686509a1141e832ac554aa55429852ea594a28d518a2944a8850ca14c9992322640ab9562aa550a694c294520a39461e63c4780cc192320570ad1542a4540a614a1f03d0790f01a0338650c81782e85c0b21602b8550800f81e8360640c41782e05a0881082003c0700d81a03204c0880f),(recBits% 11 0x343285d0aa1141e832ac552aa14c295528a3545a8a512a2143285328648c89582ac554aa14e29a52ca514929051ca28f31e4330658ca15c2b4560aa15229c5287c0f61e4340660ca1782e85c0b21602b8560800f81e03606a0d0198320620c01782e05a0881001f0360680c8130240440800f),(recBits% 11 0x343a86d0ca15426842ac556aa55429852aa514728d516a2944286326648c89902ae558aa95429a530a594828e5187a0f21e23c0660c91902b8560ab1542a4538a60f81ec3d0790ce198328640bc1742e05b0b41642b8560800fc1f03d0780d41a0330640c41802f05c0881081f03c0740e01b03404c09011),(recBits% 11 0xd0ea1b43285509a1141d552a9550a614b295528a3145a8a512a1d42994326644ac1572ac554a714d29852ca494728c3cc788f0196328648ae15a2b0558aa1522a0538a614a1ec3c8780d019c3205e0b61682c8580ac1541f03d0780d41a0320600bc1702d0440841001f03806c0d0190260480800f)]
theorem table49_0 : correct roots z49.1 d49_0 k49_0 = true := by decide +kernel
theorem single49_0 : fast roots z49.1 z49.2 d49_0 k49_0 1 = true := by decide +kernel
def q49_0 := quick z49.1 z49.2 d49_0 k49_0 2
theorem step49_0_0 : (pairRows.take 40).all q49_0 = true := by decide +kernel
theorem step49_0_1 : ((pairRows.drop 40).take 40).all q49_0 = true := by decide +kernel
theorem step49_0_2 : (((pairRows.drop 40).drop 40).take 40).all q49_0 = true := by decide +kernel
theorem step49_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q49_0 = true := by decide +kernel
theorem double49_0 : fast roots z49.1 z49.2 d49_0 k49_0 2 = true := by
  change pairRows.all q49_0 = true
  apply joinRows 40 step49_0_0
  apply joinRows 40 step49_0_1
  apply joinRows 40 step49_0_2
  exact step49_0_3
theorem checked49_0 : check roots z49.1 z49.2 d49_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table49_0 single49_0 double49_0
theorem pass49 : certify roots z49.1 z49.2 d49_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked49_0,Bool.and_self]
  · decide +kernel
theorem ready49 : ready (base roots) (OddTwo.Small.colour z49.1) z49.2 := word lab tri pass49
def z50 : ℕ × Shade := ((recBits% 11 0x720e40a4324a48c9081701a02223424821029432244408510620a308608a1140224420600a21181502804c0941201a03205c0680c), 2)
def d50_0 : Data := ⟨![[(1, 7), (8, 1), (4, 5), (2, 3), (5, 4)], [(8, 6), (7, 7), (6, 3), (5, 8), (0, 0)], [(7, 6), (8, 4), (6, 7), (2, 1), (5, 5)], [(7, 5), (4, 7), (8, 0), (3, 4), (6, 1)]], ![[], [[65], [65, 136]], [[68], [132]], [[24], [24, 257]]]⟩
def k50_0 : Cache := ![(recBits% 11 0x68750da1942684505558aad552a9550a594aa9451ca3546289510a1d4328532864cc89902b0554aa14d29852ca494828e518a28f31e23c0650c91902b4560ab15029c5287c0f61e0340650c81782e85b0b01582a84007c0f41e03606a0cc1883005e0b81102003e0740d81a03204c08810),(recBits% 11 0x68750ca1742283d06558aa95429852ea594a28e51aa314528850ea14ca191320560ab9552a8538a694b294520a30f41e43c4660c91902b8560ab15429c530a50f81ec3d0790f01a0338660ca1902e85c0b61682c0570ac1541f83e07a0f01b0350680cc1903005e0b41102104007c0d81a0320480800f),(recBits% 11 0x343a86d0ca1542283d05558aad552a9530a594728c516a254428750c650c9991320554aa14e29a528a494828c3cc790f1196328648c815a2b0558aa14e2985287c0f41e43c0680cc1943205e0ba1702d85a0b21602b8550800f81e83c06a0d0198320620c01702d0440800f81d0360680c8130240440800f),(recBits% 11 0x68750da1742a84d08a0cab1552a9530a594aa8d518a2d44a8850ea18c999232055cab15529852ca514828e518a28f41e63c8780cc194324640ae15a2b0558aa15029c530a50f41e0340670cc1902f05d0b41642b8550800f41e0360680cc1882f05a0881082003e0780e81c0360680c8130240440800f)]
theorem table50_0 : correct roots z50.1 d50_0 k50_0 = true := by decide +kernel
theorem single50_0 : fast roots z50.1 z50.2 d50_0 k50_0 1 = true := by decide +kernel
def q50_0 := quick z50.1 z50.2 d50_0 k50_0 2
theorem step50_0_0 : (pairRows.take 40).all q50_0 = true := by decide +kernel
theorem step50_0_1 : ((pairRows.drop 40).take 40).all q50_0 = true := by decide +kernel
theorem step50_0_2 : (((pairRows.drop 40).drop 40).take 40).all q50_0 = true := by decide +kernel
theorem step50_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q50_0 = true := by decide +kernel
theorem double50_0 : fast roots z50.1 z50.2 d50_0 k50_0 2 = true := by
  change pairRows.all q50_0 = true
  apply joinRows 40 step50_0_0
  apply joinRows 40 step50_0_1
  apply joinRows 40 step50_0_2
  exact step50_0_3
theorem checked50_0 : check roots z50.1 z50.2 d50_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table50_0 single50_0 double50_0
theorem pass50 : certify roots z50.1 z50.2 d50_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked50_0,Bool.and_self]
  · decide +kernel
theorem ready50 : ready (base roots) (OddTwo.Small.colour z50.1) z50.2 := word lab tri pass50
def batch : Palette := [z48, z49, z50]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact ready48
  · exact ready49
  · exact ready50
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B48
