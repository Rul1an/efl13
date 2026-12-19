module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B64
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [38, 224, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z64 : ℕ × Shade := ((recBits% 11 0x1c8548a9048290304e05409811015c02224428810921141281c8890a20c414820c2182300518991301842804b08c114190250480580a00c), 2)
def d64_0 : Data := ⟨![[(3, 6), (0, 4), (7, 5), (6, 3), (8, 0)], [(1, 6), (8, 1), (7, 3), (2, 0), (4, 5)], [(6, 8), (8, 3), (5, 5), (2, 7), (3, 1)], [(7, 0), (4, 3), (5, 4), (6, 6), (1, 5)]], ![[[9]], [[20], [132]], [[40], [260], [40, 258]], [[66], [80]]]⟩
def k64_0 : Cache := ![(recBits% 11 0x1b4768ad0d17a2d4568a50da1942e85508a0f415562ab552a614ba9551ca3545a8a512a2142992322640ac1562aa550a714c294524a39451e83cc790f11e0330658ca1922a0538a50f81ec3d0790d019c330650c81782e85c0b61682c8580ae1001f83e06a0d01983105e0740e0190260480880f),(recBits% 11 0x1b4968ed1518a2d4528750da1942684507a0aab155aa9550a614aa8e51aa2d44a8850ca14c9191320560ab1552a8538a694c296524a414728c514798f21e23c0660cb194324640a914e2985287b0f41e43c0660c81742e05b0b015c2b04007c0f41e0360680cc1883005c0b40d81a03204c09011),(recBits% 11 0x1b4968ed0518a2d43a8650aa1342283d05554aa55429852ca554a28e51aa3145a8a512a2143a8632864cc91912b0558aa94e29a530a594928e5187a0f11e032c648a91502985287b0f41e43c0660ca1902f05d0b816c2c8580ae1582a83e07a0f01a8340660c81802f05a0740d0190240440800f),(recBits% 11 0x6d25a1b414628bd16a2b45286d0ca1742a84d08a0f41a82aac556aa954a9852ca5546a8c516a254428750c650c91582ac554aa14b294524a394628a3d0798f019832c648c81522a05307c0f61e83c0680ce1983205d0b81682c8570aa1001f83d0780d41a0330620c01782d03806c0d0190240440800f)]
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
def z65 : ℕ × Shade := ((recBits% 11 0xe43a454869048190104a02b8144488104205408504a0110216418828a0134264430840c4148280490880cc1482802c0540a00e), 0)
def d65_0 : Data := ⟨![[(3, 2), (5, 7), (6, 4), (7, 6), (8, 5)], [(4, 7), (1, 5), (8, 6), (7, 4), (2, 3)], [(0, 8), (4, 6), (8, 1), (7, 7), (5, 4)], [(1, 7), (3, 6), (2, 2), (5, 8), (6, 5)]], ![[[136]], [[20], [260], [18, 260]], [[17]], [[12], [66]]]⟩
def k65_0 : Cache := ![(recBits% 11 0x1b4768ad0517a2b45286d0ca1742a84507a0caa954a9852ca554a28e518a2d4528950ea1942994326644c81582ae554aa14e29a52ca514928c5147a0f31e43c0660cb1942a0538a50f81ec3c8670cc1943205e0ba1702d8590b015c2b0550800fc1f03d06c0d41a0330620c01782e03a0700d8190260480800f),(recBits% 11 0x6d1da1b414568a50ea1b42a84d08a0d415562aa550a594aa9451ca314528750ca14c999232255cab1552a8538a694c294524a414628a3d0798f21e2330658ca192320548a814e2943e07a0f219c3305e0ba1702c8580ae1581f83e07a0f01a8340640c41802f05c0b40e01b03404c0880f),(recBits% 11 0x368ed0da0a2f4568a50ea1b42e85509a11419562aa552aa14c29652aa514728b514a2543a8632864cc91902b055caa95429c534a614b292520a38f31e43c0658c91902a0538a60f61e83c0680ce1983205e0ba1702d0590b01001f83e07a0d81a8340660c81883005e0b80e81b03404808810),(recBits% 11 0xda4b45686d0518a2f4568a50ea1b43285d09a1141a82aab554aa14c29752aa514728d518a2d44a8850ea1942993324644c81572aa550a614b29051ca28f41e43c4780cc194320538a614a1f03d87a0f019c328640bc1742d8590b015c2b0550800f01b0350680c41802f05a0740e01a02604808810)]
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
def z66 : ℕ × Shade := ((recBits% 11 0x1c8590240c8082102a04c0880ce0d10a204248450820a40c814a011221442483105208308608a2132210310610c0124240450640c41402702a0500700c), 1)
def d66_0 : Data := ⟨![[(7, 2), (5, 5), (2, 8), (0, 0), (8, 6)], [(8, 8), (6, 2), (5, 7), (7, 0), (2, 5)], [(6, 5), (1, 8), (3, 2), (4, 4), (5, 0)], [(3, 5), (6, 3), (4, 8), (8, 2), (1, 0)]], ![[[129]], [[132]], [[40], [3, 40], [40, 66]], [[18]]]⟩
def k66_0 : Cache := ![(recBits% 11 0x6d1da2b4145e8ad14a1b43285d0aa0f41a82aac556aa954a9852ea554728d518a2d43a8632864cc9191320560ab9552a8534a614b294524a394628a3cc790f019832c650c815229c5287c0f61e83c8780d01943205e0ba1702d85a0b215c2b03f07a0f01b0350680cc1903105c0b40e81a03204c0880f),(recBits% 11 0x6d25a3b4345e8b515a1d43685d09a1141e832ac554aa554295528a394628b514a2543a8650a650c999232055cab15429c534a614a292520a28f41e63c4780cc196324640a91502985287c0f61e43c0660ca1902f05d0b816c2d0590b015c2a83f07c0f41e03606a0d0198320620c01782e03806c0d0190240440800f),(recBits% 11 0x6d1da2b436828c517a2d4568a50ea1b43285509a0f41a82aac556aa55429852ea594aa9451ca3145289510a1d43285328648c89582ac554a714d298524a414728c3c8788f0192320540a714c2943e0790f0198328640bc1702d0590ac1542003f07a0f01b0350640c41802d03a0700d81a03204c09011),(recBits% 11 0x6d25a2b414628b515a2943285d0aa1341e83505558aad5529852ea594aa9451aa3145a8a512a2143a8650a650c99902b055cab15429a530a514929051ca28f41e63c4780cc196328648a915029c530a50f81ec3c8670ca1902e85a0b21582a84007e0f81e8350680cc1883005c0740e01b03204808810)]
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
def z67 : ℕ × Shade := ((recBits% 11 0xe4390104a0540981101a02b8144484908a104085088810b20c414820c21822845009a130218310610c01442804808c1101982a0520940680c), 1)
def d67_0 : Data := ⟨![[(4, 2), (7, 6), (8, 5), (5, 8), (1, 4)], [(1, 2), (5, 7), (6, 3), (7, 5), (2, 6)], [(2, 2), (4, 0), (6, 6), (3, 5), (8, 3)], [(6, 5), (5, 0), (0, 8), (8, 2), (7, 3)]], ![[[48], [48, 258], [48, 260]], [[132], [3, 132], [66, 132]], [[20], [10, 20]], []]⟩
def k67_0 : Cache := ![(recBits% 11 0xda4b436828bd15a2943685d0aa1342282aab554aa14c29752ca5146a8c514a254428750a64cc91912b055cab1552a8530a594a292520a394628a3d0790cc194324640a714c2943e07b0f41e4340670cc1942e85c0b61642c0560800f81e83c06a0d0190310600bc1701d03806c0d0190240440800f),(recBits% 11 0x1b4968ed15a0a2f45a8ad14a1d43686508a0f41a82aac554aa554296528a394628b512a1d4328532864cc89902ae554aa14e29a52ca494828a3cc790f019832c640a915029c5287c0f61e83c0670ca1902f05d0b816c2c8570ac1541f83e07a0f01a8340660c41802f05c0700d81a03204c09010),(recBits% 11 0x1b4768ad0da0a2f45a8ad0da1942e85508a0d415562aa552aa14c29752ca554728d518a2944a8850ea1942994326640ac1572aa538a694b294524a414628a3d0798f0194324640a915029c530a50f81e83c0670cc1782e85c0b41642b8550800f81e8360660c81882f05c0740e01b0240440800f),(recBits% 11 0x3692d15a0a3145a8ad14a1d43285d0aa1341a82aab554aa55429752ca554a28d518a294428650a650c9992322560ab9562aa538a694b292520a30f41e63c8780cb194320548a814a1f03d87a0f21e0338660ca1902f05d0b816c2d0590b01582003f07a0f01b0350680cc1903105c0b40e81c0320480800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B64

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B68
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [38, 224, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z68 : ℕ × Shade := ((recBits% 11 0x1c874824148190102603405702e0111221440849032042845008990a20a3085089a13014828850094124228440640c4158260280380680c), 0)
def d68_0 : Data := ⟨![[(4, 2), (5, 6), (7, 1), (2, 3), (6, 7)], [(5, 8), (1, 1), (8, 3), (7, 2), (6, 6)], [(5, 1), (1, 3), (2, 2), (3, 5), (8, 4)], [(4, 1), (7, 6), (0, 8), (8, 5), (3, 3)]], ![[[20]], [[258], [68, 258]], [[40], [258], [40, 66]], [[17], [129], [257]]]⟩
def k68_0 : Cache := ![(recBits% 11 0x1b4768ad0518a2d4568a50ea1b43285d09a1141e82aab552aa14c295528a3946a8b514a254428650a64cc91912ac554aa14d29852ca514828e5187a0f31e4330658ca1522a0538a50f81ec3d0790cc1942f05d0b81642b8560800f81e03606a0d0198320620c01782e05a0740d0190240440800f),(recBits% 11 0x1b4968ed0d18a2f4568a50ea1542283505558aa954aa8530a594aa9451ca314528950ea1942993324644c81572ac554a694c29451ca31451e83cc790f1198328648a915029c5307c0f61e83c8780d019c330650c81742e05a0b21602b05507e0f81e83c06c0d41a0310600bc1702d03a0700d8190260480880f),(recBits% 11 0x368ed15a1a2f4568a50da1542283d06a0aab1552a9550a5d4aa9451ca354628a512a1d43285328648c89902b055caa95429a530a5149290518a28f31e43c4660c91522a0538a60f81e83c8780d019c328640bc1742e05a0b21602b8550800f41e0360680c81782e05a0740e01a0260480880f),(recBits% 11 0x3692d15a1b414628b515a2943a8650ba1542682aab554aa14c29752ca514728d518a2944a85328648c89582ae554aa14e29a530a594a292520a31451e83cc790f1196328648c81522a0530a50f61e83c8680ce1983285e0ba1702c05607e0f81e0350660c81802e05a0740e01a0260480800f)]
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
def z69 : ℕ × Shade := ((recBits% 11 0x39069152190102a044064448810921142082904a0428444485109210418820c21802845009b10c214420620c2180280490901182283205209c0a814), 5)
def d69_0 : Data := ⟨![[(6, 8), (4, 0), (5, 6), (3, 1), (1, 4)], [(2, 6), (6, 3), (8, 7), (5, 4), (7, 8)], [(8, 8), (3, 0), (0, 2), (6, 1), (7, 3)], [(7, 4), (4, 8), (8, 3), (5, 2), (1, 1)]], ![[[80], [40, 80], [80, 288]], [[132], [40, 132], [80, 132]], [[9], [129], [129, 260]], [[18], [288], [80, 288]]]⟩
def k69_0 : Cache := ![(recBits% 11 0x3692d0da0a3145e8b514a1b43285d0aa1141e83505558aa954aa8530a5d4b295528a3545a8a512a1d43285326648ac1572ac554a694c296524a414728c3d0798f0198324640a91502985287c0f41e0340660c81742e05a0b21602a83e07a0f01a0330640c41782e03a0700d81a0320480880f),(recBits% 11 0xda4b436828c517a2b43a86d0ba1542683505556aa954aa852ea5546a8c516a2143a8650a650c91902b055cab14e29a528a494828e5147a0f21e23c0660ca1902a4530a50f81ec3c8780d019c330650bc1742e05a0b21602b8560800f81e83606a0d0198320600bc1702d03a0700d8130240440800f),(recBits% 11 0x3692d15a1a3145e8b50ea1b43285d09a1141955aaa550a5d4b295528a354628b514a1942994324644c81582aa550a714c296528a494628a3d0798f21e23c0658ca1902a4540a614a1f03d87a0f01a0330650c81742e05b0b41642c0560aa1001f83e0780d81a8320620c00e01a03204c0900f),(recBits% 11 0x1b436828c517a2b45286d0ba1542684506558aad552a9530a5d4b29551aa3145a8850ea18ca193324560ab1552a8534a614b294524a414728c5147a0f21e0330648c815229c530a50f81ec3d0780ce1983205d0b41642c0570aa1001f83e07a0d0198320620c01782d03a0700d0190240440800f)]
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
def z70 : ℕ × Shade := ((recBits% 11 0x3902915209070260440680ae091122144084d0320422042c831052083086009a132260428610c01442504908e0c81882904c0540a00c), 0)
def d70_0 : Data := ⟨![[(6, 3), (5, 1), (8, 4), (4, 7), (7, 2)], [(6, 6), (2, 5), (8, 7), (4, 4), (3, 1)], [(3, 8), (6, 2), (1, 4), (7, 6), (5, 3)], [(5, 6), (1, 5), (7, 3), (8, 2), (2, 4)]], ![[], [[12], [68]], [[10], [66]], [[258], [12, 258]]]⟩
def k70_0 : Cache := ![(recBits% 11 0x3692d1da0a3145e8ad14a1d43685d09a1141a82aaa552aa14ba9652aa5146a8c516a294428750ca14ca192322560ab95629c534a614b29251ca30f41e43c0660cb194320540a714a1f03d0790cc1943205e0b816c2d0590ae1582a84007e0f81e83c06a0d0198320620c01702d03a0700d81a0260480880f),(recBits% 11 0x1b4968ed0da0a3145e8a50ea1b42e85509a1141955aa9550a614ba96528a3946a8c516a2944a8850ea14ca19232255cab14e29a530a59492905187a0f21e032c650c91902a4540a714c2943d0790f01a0330640bc1702d8590ae1582a83f07c0d41a0330640bc1702d03a0700d8190240440800f),(recBits% 11 0x6d1da2b434628bd16a2b45286d0ba1542683d06a0aab1552a9530a594aa8e516a2944a8750ca14ca193324640ac1572ac550a714d292520a39451e63c8788f0196328648a814e2943d87a0f21a0338660c81782d85a0b21602b8560800f81e83606a0c41802e03806c0d0190260480800f),(recBits% 11 0x1b4968ad0d16a2b4528750aa1341e832ac556aa55429752aa514728d514a254428532864cc919132055cab1552a8538a694c294524a414728c5147a0f31e4330658ca1922a4538a60f81ec3c8780cc1943205e0ba1702c8580ae1582a83f07c0f41b0340640c01782e05a0700d0190260480880f)]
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
def z71 : ℕ × Shade := ((recBits% 11 0x1c859072052190704a05409808e0111a1141450889111214424841052083046009a130218428620c2124230440600a41402602c0540a00f), 4)
def d71_0 : Data := ⟨![[(8, 3), (3, 5), (4, 1), (1, 0), (6, 8)], [(0, 2), (2, 3), (7, 6), (3, 7), (8, 5)], [(8, 0), (4, 8), (6, 5), (5, 2), (7, 3)], [(5, 7), (1, 1), (6, 0), (2, 8), (7, 5)]], ![[[10]], [[5], [132], [5, 258]], [[48], [288], [65, 288]], [[66], [66, 132], [66, 136]]]⟩
def k71_0 : Cache := ![(recBits% 11 0x6d1da2b434628bd16a2b43a8650ba13422832ab554aa14c29752ca554a28e518a2d4528950ea1942993322640ab9562aa550a614b294520a39461e83cc788cc194320548a814e2985287c0f61e0340650c81782d85a0b21602a84007e0f01b0340620c01782d03a0700d81a0320440800f),(recBits% 11 0x1b4768ad0da0a2f45a8a50da1742a84507a0cab154aa8530a5d4728d516a2944a8850c650c9992322640ac1572a8538a614b294524a41471e83cc790f0198328648c81522a05307c0f21e0340670cc1902f05d0b816c2c0570ac1001f03c06c0d01903105e0b80e81b02604808810),(recBits% 11 0x6d25a2a3145e8b515a1d4368650ba1342283d06556aa95429652aa5146a8c516a294428750c650c99902b055caa95429c534a594a290518a28f21e0330650c915229c530a50f81ec3d0780d019c3305e0b81682c8580aa1001f83e07a0f01a8340660c81883005e0b81681d03806c0d0190260480880f),(recBits% 11 0xda4b456868c516a2b4528750da1942a84d08a0f415552a9550a594aa9451aa314528850ca14ca193322640ac1552a8538a6949290518a28f41e63c8788cc196324548a814e2983e07b0f41e43c0680ca1902f05d0b81682c0570ac1542003e0780d81a8340640c41802f05c0b40e81b03404c0880f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B68

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B72
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [38, 224, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z72 : ℕ × Shade := ((recBits% 11 0xe42a4548641c118210211021242282d032054085048810a212420830c21823005089a130210308600a6128248460880c81883004e0540680c), 1)
def d72_0 : Data := ⟨![[(7, 5), (2, 0), (3, 4), (6, 8), (8, 2)], [(5, 4), (8, 5), (0, 6), (7, 2), (6, 3)], [(4, 0), (5, 3), (6, 5), (2, 4), (1, 2)], [(3, 5), (8, 7), (5, 6), (1, 4), (7, 3)]], ![[], [[65]], [[80], [80, 260]], []]⟩
def k72_0 : Cache := ![(recBits% 11 0xda2b436828bd16a294368650ba1542283d05558aad54a9852ea594728c516a254428750c648c89902b0558aa14e29852ca514928c5147a0f31e43c4780cb192320548a814e2985287c0f61e43c0680cc1902f05d0b816c2d0590b015c2b04007e0f01b0350640c41702d03806c0c8130240440800f),(recBits% 11 0x6d25a3b4545e8b514a1d4368650aa1342282aac554aa55429852aa514728c516a2944a8650a648c89902ae558aa95429a530a594a2905187a0f31e43c4660ca1922a4540a60f61e83c8780d019c330650c81782e85b0b41642c0550800fc1f03d0780d81a8340660c81883005c0b40e81a0320480800f),(recBits% 11 0x1b4968ed15a0a3145a8a50da1942e85509a1141e832ac556aa954aa8530a594aa9451aa3145a8a512a2143a8650a64cc89582aa550a694b294524a31451e83cc790cb194320548a814e2943e07b0f41a0330650ba1702d8590b01582003e07a0f01a8340660c41802f05c0b40d81a0320480880f),(recBits% 11 0xda4b476828bd16a2943a8650aa1342283d05556aa954a9752aa514628b514a2143a8532864cc9191320560ab9562aa550a714c294524a394628a3d0798f019832c648a91502985287b0f41e4340670cc1943205e0b61682c8580ae1582003f07c0d81a0330620c01782e03a0700d81a0320440800f)]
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
def z73 : ℕ × Shade := ((recBits% 11 0x1c8548640c8082504605c0680b011c022341281902142280444881061862684c08610a18430051094124240320620c01502904805c0680c), 0)
def d73_0 : Data := ⟨![[(6, 7), (0, 2), (7, 6), (3, 4), (4, 1)], [(6, 8), (5, 2), (3, 5), (1, 4), (8, 1)], [(5, 4), (7, 7), (4, 6), (8, 5), (2, 1)], [(1, 1), (2, 4), (7, 3), (5, 7), (6, 6)]], ![[[9], [65]], [[258]], [[260]], [[68], [18, 68]]]⟩
def k73_0 : Cache := ![(recBits% 11 0x6d25a3b45686d0518a2f4568a50ea1b43285d0aa1342283aac552aa14c29752aa514728d514a2544285326648c89582ae558aa94e29a530a594928e3cc790f11e0330650c91902a4540a50f41e43c0670cc1902e85c0b61602b8550800f81e8360660c81782d03a0700d8190260480880f),(recBits% 11 0x6d1da2b4145e8b515a2943285d08a0f41a82aac556aa54c29752ca554a28e518a2944a8850ca14ca193322560ab9562aa538a614b29251ca30f41e63c8660cb1902a4540a714a1f03d8790f01a0338660c81782e05b0b41642c0570ac1542003f07a0f01b0330640c01702d03a0700d81a0260440800f),(recBits% 11 0x6d25a2b434568a50ea1942e85509a0f415562ab554aa14ba96528a3946a8c514a2543a85328644c81572ac554aa14e29a530a594a292520a39461e83cc788cc196328648a91502983e07b0f21e0338650c81782e85a0b21602b05507e0f81e03606a0cc1903005e0b81681c0360680c8130240440800f),(recBits% 11 0x1b49686d0517a2d4528750da1942e84d07a0d415562ab552aa14c297528a3946a8b512a2143285326648c89902ae550a694c296520a39451e83c8788f0198328648c814e2985287c0f61e43c0680ce1983205e0b816c2c8580ae1582a84007c0f01a8340660c41802f05c0740e01b03204c09010)]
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
def z74 : ℕ × Shade := ((recBits% 11 0x1c834869041081502604407704e01112214408450820640a508a0912216418829041862884d09910814828850094118220330500940680c), 0)
def d74_0 : Data := ⟨![[(7, 1), (6, 2), (8, 4), (5, 7), (1, 5)], [(1, 2), (0, 4), (5, 3), (8, 5), (7, 8)], [(3, 5), (8, 6), (4, 1), (7, 4), (2, 2)], [(6, 1), (3, 6), (2, 5), (4, 3), (5, 2)]], ![[[258]], [[3], [257]], [[260], [40, 260], [136, 260]], [[80]]]⟩
def k74_0 : Cache := ![(recBits% 11 0x6d25a1b414628bd15a1742a84d08a0d415562aa552a614ba9652aa354628b512a2143a8632864cc91902b055caa14d298528a494728a3d0790f11e0330648c815229c5307c0f61e83c8780d0198328640ba16c2d0580ae1582a84007e0f81e83c06a0d0198310600bc1681d03806c0d0190240440800f),(recBits% 11 0x3692d0da0a3145a8ad14a1d43285d07a0aaad552a9550a5d4aa9451aa3145a8850ea14ca193324644c81582ae558aa14d29852ca494828e514798f11e0330658c81522a05287c0f61e83c8780d019c330650c81782e85c0b215c2a83f07c0f41e03606a0d0198310600bc0e81c03606409812),(recBits% 11 0x1b4968ed15a0a2f4528750da1942a84d08a0f415562aa552a594aa9451ca3145a8a512a1d42994326640ab1552a8538a694c296528a494828e518a28f41e63c4780cc194324548a814c2943e07b0f219c328640bc16c2d0590b01581f83e07a0d81a8330600bc1701c0360680c8130240440800f),(recBits% 11 0xda3b45686d0518a2f4568750da1942e85509a1141e83505558aad552a8530a554a28e51aa3145a8a512a2143a85328648ac1572aa538a694c296524a414728c3c8788f0196328640a814e2983e07a0f01a0328640bc1702d85a0b21582a84007e0f01b0350680c01782d03a0700d0190260440800f)]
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
def z75 : ℕ × Shade := ((recBits% 11 0x1c8590690c8282304202382702e0110a2042482ca09402264288490620830c4d09810a210310610c0144240460600a81381602a0380680c), 3)
def d75_0 : Data := ⟨![[(6, 0), (8, 8), (2, 7), (3, 5), (5, 2)], [(1, 2), (4, 0), (6, 1), (5, 6), (7, 5)], [(4, 5), (0, 2), (8, 7), (6, 4), (7, 1)], [(2, 0), (3, 6), (5, 1), (7, 2), (8, 5)]], ![[[40], [68], [40, 68]], [[18], [66], [66, 129]], [[17], [65], [257]], [[12], [40]]]⟩
def k75_0 : Cache := ![(recBits% 11 0xda3b456828c517a2943a86d0ca1342283d05558aa954aa8530a5d4aa9451ca354628a512a2143a8632864cc91912b055ca714d29852ca494728c3cc790f0194324540a714c2943e0790f019c328640bc1742e05b0b41642c0570ac1542003d0780d81a0330640c41782d03a0700d0190260480800f),(recBits% 11 0x6d25a2b436828c517a2d4568a50ea1b43284d08a0d41555aaa552aa14ba9652aa5146a8c516a2143a8532864cc81582ae554aa14e296520a31451e83c8780cc194320548a714c2943e07b0f41e0340670cc1782e8590b015c2a84007e0f41e03606a0d0198310600bc1702d03a06c0d01902604808810),(recBits% 11 0x3692d0da0a3145e8ad14a1d43685d0aa1141555aaa552aa14b295528a354628b514a2143a85328648c89582ac554aa14e29852ca514928e3d0798f21e2330658ca192320548a814e2943e07b0f21a0338660ba1702d8590ae0fc1f03d0780d81a0330640c41802f05a0740e01b03204c0900f),(recBits% 11 0x6d1da1b4145e8b515a1b43285d08a0d415562aa550a614b29551ca3145a8a512a1d43194326648c89902b055cab15529c534a614a29051ca31451e83cc788f019832c548a814c2943e07b0f41e0340660ca1782e85b0b41642c0570ac1542003f06c0d41a0320620c01782d03a0700d8130240440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B72

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B76
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [38, 224, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z76 : ℕ × Shade := ((recBits% 11 0x720e40a4520a4041081301a02a2244288109211416814a1141226420831041802885089a132260438630a41282404608a110188290500540a00e), 6)
def d76_0 : Data := ⟨![[(7, 5), (6, 3), (4, 2), (0, 1), (8, 0)], [(3, 1), (8, 8), (1, 0), (7, 4), (5, 3)], [(5, 2), (6, 7), (7, 1), (3, 5), (2, 0)], [(5, 4), (6, 2), (2, 5), (8, 7), (4, 0)]], ![[[65], [129], [65, 258]], [[10], [130], [48, 130]], [[12], [136], [12, 66]], [[20], [288], [20, 258]]]⟩
def k76_0 : Cache := ![(recBits% 11 0x6d1da2b4345a8ad14a1b42e85507a0d415562ab554aa54c29752ca554728d518a2d44a8632864cc81582ae558aa14e298528a49471e83c4780cc196328648c815229c530a50f81ec3c8780d019c328640bc1742d8590ac1542003f07a0f01b0350680c81782e05a0740d8190260440800f),(recBits% 11 0x1b4768ad0518a2f45a8750da1542684507a0aab1552a9530a594aa9451ca2944a8750ca14ca193324644c81582ae558aa14e29a52ca494828e518a28f31e43c4658ca1922a0538a50f81ec3d0680cc1943205e0ba16c2d0590b015c2b0550800fc1f03d06a0cc1883005c0700d81a03204c0800f),(recBits% 11 0x1b4968ad0d17a2b4528750da1942e84d08a0f41a82aac550a5d4aa9451ca3545a8a512a2143194326648c81572ac550a714d294524a39451e83cc788cc194324548a814e2983e07a0f21e0338660ca1902f05c0b61682c8580ae1541f03d06c0d01983205e0b81681c0360680c8130240440800f),(recBits% 11 0xda4b434628ad14a1d43285509a0f41a82aac554aa55429852ea554a28e51aa3145a8a512a2143a85326648c81582ae550a714d298528a494828a3cc790f119832c650c91522a0538a60f61e83c8780ce1942e85b0b415c2b0550800fc1e03606a0d0198320600bc1702d03a0700d01902604808810)]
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
def z77 : ℕ × Shade := ((recBits% 11 0xe43a4548641480825026043814448851020a410815021422244448810714426043085108188300510a01282484808a0c41582402c0500700d), 0)
def d77_0 : Data := ⟨![[(0, 4), (4, 1), (6, 3), (7, 6), (5, 8)], [(5, 6), (1, 4), (8, 1), (2, 8), (6, 5)], [(1, 2), (2, 6), (5, 3), (8, 7), (7, 1)], [(3, 3), (7, 4), (4, 6), (8, 2), (6, 1)]], ![[[65], [80], [129]], [[260], [288], [10, 288]], [[258]], [[80], [12, 80], [80, 258]]]⟩
def k77_0 : Cache := ![(recBits% 11 0x1b4768ad0da0a3145e8b515a1d43685d0aa1342283d06558aa954aa8530a594aa9451ca3145a8a512a18ca1932b055caa95429c534a594a290518798f21e032c650c915029c5307c0f61e83c0680ce1902f05d0b81682c8580ae1001f83e07a0f01a8340660c81883005e0740e01b03404c08810),(recBits% 11 0xda3b434628a50ea1b42a84d08a0d415562ab554aa55429852ca554a28d518a2944a8850ea1942993324640ab1552a8534a614a28e518a28f41e63c8788cc196328548a814e2983d87a0f21e0340660ca1902f05d0b81682c8580ae1582a84007c0f41e0360680c81883005c0b40d81a03204c09011),(recBits% 11 0xda4b436828c516a2943a85d09a0f41a82aaa552aa14ba96528a354628b510a1942994326648c89902b0558aa14e29a530a594929051ca31451e83cc788f019832c648c81522985287c0f61e83c8780d019c3205e0b816c2c8580ae1582003f07c0d81a8340660c01782e05a0740e01b03204c09011),(recBits% 11 0x6d25a2b436828c516a2943a8650ba1341e83505558aad5529852ea594a28e51aa3145289510a1cc99902ae558aa95429a530a594a29051ca31451e83cc788f019832c650a915029c530a50f81ec3c8680ce1942f05d0b61682c8560aa1001f03d06c0d41a0330600bc1701d03806c0d0190260480800f)]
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
def z78 : ℕ × Shade := ((recBits% 11 0x720e40a4320209c06704e0508a0b40850085105208308608c01442684c0870c61482504908c1101802a0520a01302502c0540a00d), 1)
def d78_0 : Data := ⟨![[(5, 0), (8, 5), (1, 3), (6, 8), (7, 4)], [(5, 2), (0, 0), (8, 7), (2, 3), (3, 5)], [(7, 5), (4, 0), (8, 6), (5, 3), (6, 7)], [(7, 7), (3, 3), (2, 6), (4, 2), (6, 5)]], ![[[66], [130], [258]], [[5], [5, 40]], [[48]], [[132], [65, 132]]]⟩
def k78_0 : Cache := ![(recBits% 11 0xda4b4768a8c516a2943a86d08a0f41555aaa552a5d4b295528a2d4528850ea1942994324644c81582ac554a594a292518a28f41e63c8788cb194324548a714c1f03d0790f019c330650c81782e85b0b41642c0570aa1001f83e07a0f01b0350660c81883005e0b81681d03806c0d0190260480800f),(recBits% 11 0x6d25a3b434628ad14a1d43685509a1141555aaa550a614b29551ca354628b514a254428750a650c9992322640ac1562a8538a694c296528a494728a3d0798f1196328648a915029c3d87a0f21e0340660ca1902f05d0b816c2d0580ae1541f03d0780d4198320600bc1681d03204c09011),(recBits% 11 0x1b49686d0518a2f4568a50ea1b42a84d08a0d415562ab554a614ba9652aa3946a8c516a254428750c64cc91902ae558aa14d29852ca514728c514790f0198328648c815229c530a50f81ec3d0780d019c330640bc1742d0590b015c2003f07c0f41e0350680cc190310600b81681c0360680c8130240440800f),(recBits% 11 0xda4b4768ad0da0a3145e8ad14a1d4368650ba1542684507a0d415562ab554a614aa8e51aa3145a89510a1d43192322640ab9552a8534a614b294520a39451e83c8788cc196328640a915029c530a50f81e83c0680ca1902f05b0b415c2b0550800fc1e03606a0d01883005a0740e01a0260440800f)]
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
def z79 : ℕ × Shade := ((recBits% 11 0x3906915209052060941182101dc122244284d05208408508a0940222428848c31442845009810a21029050092120230450620c01582502c0380680c), 6)
def d79_0 : Data := ⟨![[(4, 1), (7, 3), (2, 0), (5, 2), (1, 4)], [(7, 0), (8, 4), (6, 3), (3, 1), (0, 5)], [(8, 3), (6, 1), (4, 4), (7, 7), (5, 0)], [(1, 2), (8, 1), (5, 5), (3, 4), (6, 8)]], ![[[18], [18, 68]], [[65], [129]], [[80], [33, 80], [80, 258]], [[10]]]⟩
def k79_0 : Cache := ![(recBits% 11 0x1b4968ad0da0a3145e8ad14a1b42e85509a1141e83505558aad552a8530a5d4a28d518a2944a8850e650c9992322560aa95429a530a594a292520a31451e83c8788cc194324640a914e2943e07b0f21a0338650ba1702c8580ae1582003f0780d41a0330640c41782e05a0700d0190240440800f),(recBits% 11 0x1b4968ed15a0a3145e8b514a1d43686508a0f415562aa552a614ba9652aa354628b50ea18ca193322640ac1572aa550a714d296528a41461e83cc790f11e0330650c91902a0530a50f81e83c8670cc1943205e0ba16c2d0580ae1582a84007a0f01b0340660c81782e05a0700d8190240440800f),(recBits% 11 0x6d1da2b434628b515a1b43285d09a1141e832ac554aa55429852ca554a28e518a2d4528950ea14ca1902b055cab15429c534a614a29051ca28f31e23c0650c91902a0538a60f61e43c0680ce1943205e0ba16c2c8580ac1542003f07c0f41b0350680cc190310600bc1702d03a0700d0190260440800f),(recBits% 11 0x6d25a3b414628bd16a2943a86d0ca1141e82aac554aa55429752ca554a28e51aa2d44a8850ea14c9992322640ab9562aa534a614b29051ca31451e63c4780cc192320548a814c2943e07a0f21e0340670ca1902f05d0b816c2c8580ae1582a84007c0f41e0340660c41782e03a06c0d01902604808810)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B76
