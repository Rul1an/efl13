module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B44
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

def z44 : ℕ × Shade := ((recBits% 11 0x1c8590690d209252464840980d011c13804408450820a4128210294122042c610a2142224440870c61282404608a110188260340580a80c), 2)
def d44_0 : Data := ⟨![[(8, 8), (6, 7), (7, 0), (0, 3), (5, 1)], [(7, 4), (4, 1), (2, 8), (8, 0), (6, 6)], [(2, 5), (8, 1), (3, 7), (6, 4), (5, 0)], [(3, 5), (8, 4), (1, 6), (4, 3), (7, 8)]], ![[[33], [65], [33, 130]], [[20], [68]], [[68], [10, 68], [40, 68]], [[18], [24], [6, 24]]]⟩
def k44_0 : Cache := ![(recBits% 11 0xd0ea1b43285d09a0f41955aa9550a614aa9451ca354528950ca14ca193324640ab9562a8538a694c292514798f21e23c0658ca192320560ab15429c5307c0f61e83c8680ce1943205e0ba1702d85a0b215c2a84007e0f81e83c06c0d4198320620bc1702d0440841001f03c0740d81a0320440800f),(recBits% 11 0x1a1d43285d0aa1341e83505558aad5529852ea554728d518a2d44a8850ea18c999232055caa14d296528a394628a3d0798f2196328648c815c2b4560ab1542a4540a614a1f03d8780d01902f05d0b81682c8580ae1542003f07a0f01b0340660c81883005e0b81102103e0700d0190260480880f),(recBits% 11 0xd0ea1b43285509a1141d562ab550a614ba9652aa3946a8b514a254428750ca14ca192322640ac15629c530a594a28e518a28f21e23c0658c91902b4560ab1542a0538a614a1f03d8790f019c330650bc1742e05b0b21602b0550800fc1e8350660c81882e05a0881001f03a0700d81a0260480880f),(recBits% 11 0x68750da1542684507556aa954a9652aa5146a8b514a2143a8650a650c9191320560ab9562aa550a694b294524a414728c5147a0f21e0330658c915c2ac550a814e2985287a0f21a0330650c81782d8590ae1582a84007e0f81e83606a0cc1883005e0881081e03a0700d0190260480800f)]
theorem table44_0 : correct roots z44.1 d44_0 k44_0 = true := by decide +kernel
theorem single44_0 : fast roots z44.1 z44.2 d44_0 k44_0 1 = true := by decide +kernel
def q44_0 := quick z44.1 z44.2 d44_0 k44_0 2
theorem step44_0_0 : (pairRows.take 40).all q44_0 = true := by decide +kernel
theorem step44_0_1 : ((pairRows.drop 40).take 40).all q44_0 = true := by decide +kernel
theorem step44_0_2 : (((pairRows.drop 40).drop 40).take 40).all q44_0 = true := by decide +kernel
theorem step44_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q44_0 = true := by decide +kernel
theorem double44_0 : fast roots z44.1 z44.2 d44_0 k44_0 2 = true := by
  change pairRows.all q44_0 = true
  apply joinRows 40 step44_0_0
  apply joinRows 40 step44_0_1
  apply joinRows 40 step44_0_2
  exact step44_0_3
theorem checked44_0 : check roots z44.1 z44.2 d44_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table44_0 single44_0 double44_0
theorem pass44 : certify roots z44.1 z44.2 d44_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked44_0,Bool.and_self]
  · decide +kernel
theorem ready44 : ready (base roots) (OddTwo.Small.colour z44.1) z44.2 := word lab tri pass44
def z45 : ℕ × Shade := ((recBits% 11 0xe43a4548205405808e05c02224248410520941050889111220428849051802885088910c188308600a21242404608a0c41802403005c0700c), 3)
def d45_0 : Data := ⟨![[(6, 8), (5, 7), (8, 2), (2, 4), (7, 1)], [(8, 1), (6, 0), (1, 8), (4, 5), (0, 7)], [(8, 6), (5, 5), (4, 0), (3, 8), (7, 2)], [(3, 2), (7, 6), (8, 7), (5, 8), (6, 1)]], ![[[68]], [[3]], [[40], [20, 40], [40, 129]], [[40], [40, 68]]]⟩
def k45_0 : Cache := ![(recBits% 11 0x68750ba1542684506a0aaa954aa852ca554a28d518a294428750ca14ca192322560ab14e29a530a5949290518798f21e0330658ca1902b8568aa15229c5287c0f61e83c0680ca1902f05d0b816c2d0590b015c2b0550800f81e83c06c0d41a0330640c01782e05a0800f81e03a06c0d0130240440800f),(recBits% 11 0xd0ea1b42e84507a0cab155aaa552aa14c29652aa5146a8b514a2143a85328648c81572ac550a714d294520a39451e83c8788cc196328648c815c2b4558aa15029c530a50f41e43c0680cc1943205e0b61682b8560aa1001f83e07a0f01b0350640c01782e0440840f81c0340640800f),(recBits% 11 0x343a86d0ca1742684507a0caa954aa852ea594a28d518a2d4528850ca14ca193322640ac1572ac554aa14e29a530a594828e518a28f41e63c0660ca15a2b0550a915029c5287c0f21e0338650c81782e85b0b41642c0560800f81e83c06c0cc1903105e0b8168220420800f81e03a06c0d0190260480880f),(recBits% 11 0x343a86d0ba1542684506a0aab155aaa530a5d4b29451ca3545289510a1d42993324644c81572aa550a694c294520a39461e43c4780cc1942b8560ab15229c530a50f81ec3c8680ce1983285e0ba1702d85a0b21602b8550800fc1f03d06c0d41a0330600bc1702104007c0f01d0360680c8130240440800f)]
theorem table45_0 : correct roots z45.1 d45_0 k45_0 = true := by decide +kernel
theorem single45_0 : fast roots z45.1 z45.2 d45_0 k45_0 1 = true := by decide +kernel
def q45_0 := quick z45.1 z45.2 d45_0 k45_0 2
theorem step45_0_0 : (pairRows.take 40).all q45_0 = true := by decide +kernel
theorem step45_0_1 : ((pairRows.drop 40).take 40).all q45_0 = true := by decide +kernel
theorem step45_0_2 : (((pairRows.drop 40).drop 40).take 40).all q45_0 = true := by decide +kernel
theorem step45_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q45_0 = true := by decide +kernel
theorem double45_0 : fast roots z45.1 z45.2 d45_0 k45_0 2 = true := by
  change pairRows.all q45_0 = true
  apply joinRows 40 step45_0_0
  apply joinRows 40 step45_0_1
  apply joinRows 40 step45_0_2
  exact step45_0_3
theorem checked45_0 : check roots z45.1 z45.2 d45_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table45_0 single45_0 double45_0
theorem pass45 : certify roots z45.1 z45.2 d45_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked45_0,Bool.and_self]
  · decide +kernel
theorem ready45 : ready (base roots) (OddTwo.Small.colour z45.1) z45.2 := word lab tri pass45
def z46 : ℕ × Shade := ((recBits% 11 0x1c87486904918150260438270288910a204248210320428444c8510820a308608c014421c28049090118228320600ac1201a0320540a00e), 8)
def d46_0 : Data := ⟨![[(6, 7), (5, 5), (8, 4), (7, 0), (3, 2)], [(5, 3), (4, 2), (0, 7), (8, 6), (6, 1)], [(7, 3), (3, 6), (8, 5), (5, 1), (1, 2)], [(8, 1), (7, 2), (2, 7), (6, 0), (4, 5)]], ![[[40], [136]], [[17], [48], [65]], [[130], [12, 130]], [[20], [20, 65]]]⟩
def k46_0 : Cache := ![(recBits% 11 0x68750da1742683505554aa54c295528a394628b514a2543a8532864cc89582ae558aa94e29a530a414728c3d0798f2196320570ac1542a4540a714a1e83c8780d019c330650c81782e85c0b61682c8580ae1582a83f07c0f01a8340660c81802f05c0b41102104007c0f01d03806c0d0190260480800f),(recBits% 11 0xd0ea1742a84d06a0aab155aa9550a614ba9652aa5146a8c516a2944a8850ca14c999232055cab1552a8534a614b294520a28f41e6330658ca1922b8568ac1562a4540a60f81ec3d0780ce1983205e0ba1702c8550800fc1f03d0780d81a8340660c81802e05a0881001f03c0740e01a0260480800f),(recBits% 11 0xd0da1742a84d08a0d415562ab554a614ba9652aa3145a89510a18ca193324644c81582ae558aa95429a52ca514828e518a28f41e43c4780cc194320560ab1542a4538a614a1f03d87a0f01a0330650c81742e05b0b21602b8550800fc1e0350680c81882f05a0841001e03a0700d81a0240440800f),(recBits% 11 0xd0ea1b42e84d07a0cab155aa8530a5d4a28e51aa314428750a648c89902b0554aa14c296528a494728a3cc788f019832c650c91902b8560ab1542a4540a714c2943d0790f019c3285d0b816c2d0580ae1582a83f07a0f01b0350680cc190310600bc1702204207c0f01d0380680c8130240440800f)]
theorem table46_0 : correct roots z46.1 d46_0 k46_0 = true := by decide +kernel
theorem single46_0 : fast roots z46.1 z46.2 d46_0 k46_0 1 = true := by decide +kernel
def q46_0 := quick z46.1 z46.2 d46_0 k46_0 2
theorem step46_0_0 : (pairRows.take 40).all q46_0 = true := by decide +kernel
theorem step46_0_1 : ((pairRows.drop 40).take 40).all q46_0 = true := by decide +kernel
theorem step46_0_2 : (((pairRows.drop 40).drop 40).take 40).all q46_0 = true := by decide +kernel
theorem step46_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q46_0 = true := by decide +kernel
theorem double46_0 : fast roots z46.1 z46.2 d46_0 k46_0 2 = true := by
  change pairRows.all q46_0 = true
  apply joinRows 40 step46_0_0
  apply joinRows 40 step46_0_1
  apply joinRows 40 step46_0_2
  exact step46_0_3
theorem checked46_0 : check roots z46.1 z46.2 d46_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table46_0 single46_0 double46_0
theorem pass46 : certify roots z46.1 z46.2 d46_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked46_0,Bool.and_self]
  · decide +kernel
theorem ready46 : ready (base roots) (OddTwo.Small.colour z46.1) z46.2 := word lab tri pass46
def z47 : ℕ × Shade := ((recBits% 11 0x1c83486904928150260340580888910a2042484505a0540850c8810a210418828c118028c45089110210310520a2140240460880c8180290320600b80e), 3)
def d47_0 : Data := ⟨![[(3, 6), (4, 0), (8, 1), (7, 5), (5, 2)], [(2, 2), (5, 6), (8, 0), (6, 7), (7, 4)], [(8, 8), (2, 0), (6, 2), (4, 6), (5, 5)], [(7, 1), (0, 2), (8, 5), (6, 4), (1, 0)]], ![[], [[132], [132, 257]], [[80], [12, 80]], [[3], [66], [33, 66]]]⟩
def k47_0 : Cache := ![(recBits% 11 0x343a86d0ba1342283505558aa954a9852ca554728c516a2944a8750ca14ca193324640ac1572aa550a714c296528a494828e518798f21e032c650c915a2b0558aa1502985287c0f61e8340670cc1902f05d0b41642b8550800f81e8350680cc1883005e0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0xd0ea1b42a84d06a0aaa954aa852ea5946a8c516a294428750ca14ca192322640ac1562aa538a614b294524a39451e83cc790f019832c650c815c2b0550a915029c5287b0f41e43c0680cc1942f05d0b816c2d0590b015c2b0550800fc1f03d06c0d41a0330620c01702d0440841001f03a0700d81a0240440800f),(recBits% 11 0x68750ca1742684507a0cab155aaa552aa14c296528a3946a8c516a254428750ca14ca1912b055caa14d296528a494628a3c8788f0196328648ad1582ac550a814e2985287c0f41e43c0680cc1902f05c0b61682b8560aa0fc1f03c06c0d4198320620c01782d0440841001e03a0700d8130240440800f),(recBits% 11 0x1a1b42e85509a11415562ab554aa54c29752ca5546a8c516a2544287328648c89902b0558aa94b294524a39451e83cc790f11e0330658ca192320568ac1562a8548a814e1f03d0790f01a0338660ca1902e85c0b61642c0550800fc1e83c06a0d01903005e0b41082003e0780e81c0360640880f)]
theorem table47_0 : correct roots z47.1 d47_0 k47_0 = true := by decide +kernel
theorem single47_0 : fast roots z47.1 z47.2 d47_0 k47_0 1 = true := by decide +kernel
def q47_0 := quick z47.1 z47.2 d47_0 k47_0 2
theorem step47_0_0 : (pairRows.take 40).all q47_0 = true := by decide +kernel
theorem step47_0_1 : ((pairRows.drop 40).take 40).all q47_0 = true := by decide +kernel
theorem step47_0_2 : (((pairRows.drop 40).drop 40).take 40).all q47_0 = true := by decide +kernel
theorem step47_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q47_0 = true := by decide +kernel
theorem double47_0 : fast roots z47.1 z47.2 d47_0 k47_0 2 = true := by
  change pairRows.all q47_0 = true
  apply joinRows 40 step47_0_0
  apply joinRows 40 step47_0_1
  apply joinRows 40 step47_0_2
  exact step47_0_3
theorem checked47_0 : check roots z47.1 z47.2 d47_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table47_0 single47_0 double47_0
theorem pass47 : certify roots z47.1 z47.2 d47_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked47_0,Bool.and_self]
  · decide +kernel
theorem ready47 : ready (base roots) (OddTwo.Small.colour z47.1) z47.2 := word lab tri pass47
def batch : Palette := [z44, z45, z46, z47]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready44
  · exact ready45
  · exact ready46
  · exact ready47
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B44
