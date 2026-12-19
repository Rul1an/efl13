module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B28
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

def z28 : ℕ × Shade := ((recBits% 11 0x1c8148a90d20923242033834448850520840a81088909210418828c2114224428610a414425049090118220320600a81201802c0540a00f), 0)
def d28_0 : Data := ⟨![[(3, 8), (8, 2), (7, 4), (4, 3), (6, 1)], [(7, 7), (3, 3), (8, 6), (2, 8), (5, 5)], [(2, 4), (6, 5), (1, 2), (8, 8), (5, 7)], [(6, 4), (5, 1), (7, 2), (4, 8), (8, 5)]], ![[[24]], [[12], [136]], [[68]], [[48], [48, 130]]]⟩
def k28_0 : Cache := ![(recBits% 11 0x343a86d0ca1542684505558aad54a9852ea554a28e51aa2d4528950ca14c919132055cab15429852ca514828e518a28f41e23c0660cb194324570ad1582ac550a915029c5287c0f41a0330650c81782e05b0b41642b8560aa1001f83e07a0d81a8330600bc1702104007c0f01d03806c0d01902604808810),(recBits% 11 0x68750da1742a84d08a0d415562ab530a594aa8d518a2d44a8850e650c9992322640ac1562aa550a714d298528a494828c514798f21e23c0658ca1902b4558aa15029c530a50f81ec3d0780d01943205e0ba1702d8580ae1582a83e0780d81a8340640c41802f05a0881001f03c0740d81a0260440800f),(recBits% 11 0x1a1d42e85509a0f419562ab554aa55429852ea594aa8e51aa2944a8850ea1942994326648c81582ae538a694a292520a39451e63c8788cb194324640ad1562a8540a614a1f03d8790f01a0338660ca1742d85a0b21602b8550800fc1f03606a0cc1883005e0b81682204207c0e01b03404c0800f),(recBits% 11 0x1a1b43285d0aa1141e832ac556aa55429852ea554a28d516a2944a8850ca14ca192322560ab95529c534a614b292520a39461e83c8660cb194320570ad1582a8548a814a1f03c8780d0198328640bc1702d85a0ae1582a83f07c0f41e03606a0d0198310600bc168220420800f01d03806c0d0190260440800f)]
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
def z29 : ℕ × Shade := ((recBits% 11 0x1a4324a4840b80b011c138144288109a0840c810a011122041882904184304600a011421c31852092120228320620c01502804c0640700d), 3)
def d29_0 : Data := ⟨![[(6, 4), (2, 1), (5, 2), (4, 6), (8, 7)], [(5, 0), (1, 7), (6, 8), (7, 4), (8, 6)], [(2, 6), (8, 1), (4, 5), (7, 2), (3, 0)], [(3, 6), (7, 7), (6, 5), (0, 1), (8, 4)]], ![[[20], [48], [80]], [[34], [66], [258]], [], [[9], [65], [129]]]⟩
def k29_0 : Cache := ![(recBits% 11 0x686d0ca1742a84507a0d415562ab554aa55429852ea594a28e51aa3145289510a1d43285328648ac1572ac538a694c296520a39461e23c0660cb1902b8568ab1522a0530a50f81e83c8780d01982f05c0b61682c8560aa0fc1f03c06c0d41a0330640c41802f05c0881081e03a0700d8190260440800f),(recBits% 11 0xd0da1542283d06a0aab1552a9550a614aa9451ca314528950ea1942994326644c81582ae554aa14e29a524a41451e83cc790cc196328648ae1582a4540a60f81ec3c8780d0198328640bc1742e05a0b21602b8560aa1001f83e0780d81a8340640c41782e05a0881082003c0740e01b0340480880f),(recBits% 11 0x68750da1942a84d08a0f415552a9550a614b29551ca314528950ca14ca193320560ab9562aa534a614b294524a414728c5147a0f31e23c0658ca1902b8568ac1562a8548a814e2985287b0f21e0340670ca1782e85b0b41642b05507e0f81e8350660c81802f05c0b41102003e0700d81a02604808810),(recBits% 11 0x1a1b43285d0aa0f41a82aac556aa94c29752ca514728c514a2542994322640ac1572aa550a714d296528a49451e83cc790f0198328648ad1582ac550a914e2985287c0f61e83c8670cc1943205e0ba1702d85a0b215c2b0550800fc1f03606a0cc1782e0440841001f03c0740d81a03204c08810)]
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
def z30 : ℕ × Shade := ((recBits% 11 0x390e9140880d015c13804448850920428044c8490820c414820c2182300508a011221c308520a2128228440600ac0d0190300540700c), 8)
def d30_0 : Data := ⟨![[(8, 5), (6, 2), (7, 3), (1, 6), (5, 1)], [(8, 3), (5, 6), (7, 7), (4, 5), (6, 0)], [(3, 7), (2, 5), (6, 6), (7, 2), (5, 4)], [(0, 4), (3, 5), (8, 7), (2, 3), (4, 0)]], ![[[34], [66], [258]], [[48], [48, 66]], [[132], [136], [65, 132]], [[9], [17], [6, 9]]]⟩
def k30_0 : Cache := ![(recBits% 11 0x1a1942e84d07a0cab154aa8530a5d4aa9451ca2d4528850ca14c9992320560ab9562a8538a514929051ca28f31e43c4780cb192320560aa15029c530a50f81ec3d0780d0198328640bc1702d85a0b21602b05507e0f81e83c06c0d0198320620c01782e05a0881001f03c0740e01b03204c08810),(recBits% 11 0x1a1d4368650ba1342283aac556aa14c29752aa5146a8b514a254428650a648c89902ae558aa95429a530a594828c5147a0f019832c650ae15a2b0550a915029c5287c0f41e43c0680cc1902f05c0b61682c8570ac1001f83e07a0f01b0350680cc1903005e0b81682204207c0f01d03806c0d0190260440800f),(recBits% 11 0x1a1d4368650ba1542684506a0aab154a96528a394628b514a2543a8650a650c9991320560ab95429c534a594a292520a30f31e43c4658ca1922b0558aa15029c530a50f81e83c8680ce1902e85c0b61682c8580ae1582a84007e0f81b0350680cc1883005e0b8110210400740d8190260480880f),(recBits% 11 0xd0ea1b42e85509a11419562ab554aa14c29652aa354628b514a254428750c64cc9191320560ab1552a8538a614b294524a41461e63c4780cc194320570ad1582ac550a915029c5307b0f41e0330650c81742e05b0ae1582003e0780d81a8340640c01782203e0780e81b03404c09011)]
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
def z31 : ℕ × Shade := ((recBits% 11 0x1c8548248c0981101a023817008490820a412821039432244448810620a308600a311418830860094124220320620a81402504806c0b00d), 0)
def d31_0 : Data := ⟨![[(7, 1), (6, 2), (5, 6), (8, 7), (2, 3)], [(6, 5), (3, 2), (4, 3), (7, 6), (1, 1)], [(8, 8), (5, 1), (4, 2), (6, 4), (0, 7)], [(5, 7), (3, 4), (8, 6), (7, 2), (2, 1)]], ![[[68]], [[10], [18]], [[17], [80]], [[12], [12, 130]]]⟩
def k31_0 : Cache := ![(recBits% 11 0x68650ba1542683d06a0aab155aaa552a5d4b29551ca3145a89510a1d43194326648c81562a8538a694c294524a41451e83cc788f019832c648c815c2b4558aa1522a0530a50f81e83c8780ce198328640bc1742d85a0b21602b85607e0f41e03606a0d0198320600bc1702d0420800f81e03806c0d0190260480880f),(recBits% 11 0xd0da1742a84d08a0f419562aa550a614b295518a2d4528950ea1942994326644ac1572ac554a694c296524a39461e83cc788cc196328640ad1582ac550a915029c530a50f81ec3c0680ce1943205b0b41602b0550800f81e0350680c41802d0420800f81e03a0700d81a0320480880f),(recBits% 11 0xd0ea1b43285d08a0f419562ab554aa55429852ea594aa9451aa3145a8a510a1d43194322558aa95429c530a594a28e518a28f41e63c0660cb1942b8560aa15029c5287b0f21e0340670ca1902f05d0b61682c0550800fc1f03d0780d81a8340660c81802f05c0b41102104007c0d81a0320480800f),(recBits% 11 0x1a1d43685d0aa1342283505558aa95429652aa514728c516a2543a8650a650c9992322640ab9562aa538a694c296528a494828c5147a0f31e43c4660cb1942b8568ac1522a0538a60f81ec3d0670cc1943205e0ba16c2d0580ae1582a83f0780d81a8340640c41802f05a0841001f03c0700d8190260440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B28
