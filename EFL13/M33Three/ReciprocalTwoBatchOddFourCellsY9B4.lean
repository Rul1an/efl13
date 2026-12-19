module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B4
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

def z4 : ℕ × Shade := ((recBits% 11 0x1c8724204c0880d015c0a214408490820a41281902a04284504a0111220428841041843045188a10c210310600a4114220320620a01301a0320600b80d), 3)
def d4_0 : Data := ⟨![[(2, 0), (7, 4), (8, 2), (1, 8), (6, 6)], [(8, 4), (4, 2), (5, 7), (7, 1), (0, 0)], [(2, 2), (6, 4), (3, 7), (8, 5), (5, 0)], [(6, 8), (3, 2), (7, 0), (8, 7), (4, 1)]], ![[[130]], [[129], [20, 129]], [], [[80]]]⟩
def k4_0 : Cache := ![(recBits% 11 0xd0ea1742a84506a0aab155aaa550a614ba96518a2944a8850ea14c9992322640ab9562aa530a594a29051ca31451e63c8788f0198328648c815c2b0550a915029c530a50f81ec3d0790f01a0338660bc1702d8590b015c2b05507e0f81e8360680cc190310600bc1682204007c0e81b03404c0800f),(recBits% 11 0x68750da1942e84507a0cab1552a9550a614b295528a394628b514a1942994326640ac1572ac554aa14e29a530a594a28e518a28f41e63c0660cb192320570ad1562a0530a50f81ec3d0780d019c3305d0b81682c0570aa1001f83e07a0f01b0340660c81802f05c0881081f03c0700d81a0320480880f),(recBits% 11 0x68750ca1742a84d07a0d415562ab552aa14c29652aa3946a8c516a2944a8850ca14ca193320560ab95629c530a514929051ca28f31e43c4780cb192320568ac15429c530a50f81e43c0680ce1982e85c0b61682c8580ae1582a84007e0f41b0350660c81883005a0881081f03a0700d81a02604808810),(recBits% 11 0xd0ea1942e85509a0f41a82aac556aa14c29752aa514728d516a2944a8650a648c89582ae558aa94e29a530a594828e518798f21e23c0660cb1942b8568ac1562a8548a814e2985287b0f41e0338660ca1902e85b0b41602b8560aa1001f83e0780d41a0320620c01782d0440800f81e03a0700d81a0260480880f)]
theorem table4_0 : correct roots z4.1 d4_0 k4_0 = true := by decide +kernel
theorem single4_0 : fast roots z4.1 z4.2 d4_0 k4_0 1 = true := by decide +kernel
def q4_0 := quick z4.1 z4.2 d4_0 k4_0 2
theorem step4_0_0 : (pairRows.take 40).all q4_0 = true := by decide +kernel
theorem step4_0_1 : ((pairRows.drop 40).take 40).all q4_0 = true := by decide +kernel
theorem step4_0_2 : (((pairRows.drop 40).drop 40).take 40).all q4_0 = true := by decide +kernel
theorem step4_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q4_0 = true := by decide +kernel
theorem double4_0 : fast roots z4.1 z4.2 d4_0 k4_0 2 = true := by
  change pairRows.all q4_0 = true
  apply joinRows 40 step4_0_0
  apply joinRows 40 step4_0_1
  apply joinRows 40 step4_0_2
  exact step4_0_3
theorem checked4_0 : check roots z4.1 z4.2 d4_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4_0 single4_0 double4_0
theorem pass4 : certify roots z4.1 z4.2 d4_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked4_0,Bool.and_self]
  · decide +kernel
theorem ready4 : ready (base roots) (OddTwo.Small.colour z4.1) z4.2 := word lab tri pass4
def z5 : ℕ × Shade := ((recBits% 11 0xe41a4724a48c908150220238270084d0520940c815021102144248410620a308608a0114214420620a2140240470640c41482804c0900c816), 1)
def d5_0 : Data := ⟨![[(8, 3), (7, 4), (6, 2), (4, 7), (1, 8)], [(4, 5), (8, 0), (7, 3), (5, 2), (6, 4)], [(3, 7), (8, 4), (2, 0), (5, 8), (0, 2)], [(6, 3), (2, 5), (8, 6), (5, 0), (3, 2)]], ![[[66]], [[80], [33, 80]], [[5]], [[12], [12, 33], [12, 80]]]⟩
def k5_0 : Cache := ![(recBits% 11 0xd0da1942e84d08a0f419562ab554aa14ba96528a354628a512a1d42994322640ac1572aa550a594a292520a31451e83c8788f019832c650c91902b4560aa1522a0538a60f81e83c0680cc1942e05b0b415c2b0550800fc1f03d0780d41a0330620c01782e05a0840f81e03a0700d8190240440800f),(recBits% 11 0x1a1d43686509a1141e82aac556aa14c29752aa514728d516a2944a8850ca14c99922ae558aa95429a530a594a29051ca31451e83c8788cc194324640ac1562a8548a614a1ec3d0790d019c3285e0ba1702d8590b015c2b04007e0f81e83c06c0d4198320620c01782e0440800f81e03806c0d0190260480880f),(recBits% 11 0x343a86d0ca1542283d05558aad54a9852aa514728d518a2d4528850ea18ca193322640ac1572aa550a714d29852ca414728c5147a0f21e23c0660ca1922b8560aa14e2985287c0f61e8340670ca1902f05d0b816c2d0570ac1542003f07a0d81a8340660c01782e04207c0f01c0320480800f),(recBits% 11 0xd0ea1b42a84d08a0d415552a9550a614ba96528a3946a8b514a254428750ca14ca192322560ab95629c534a614b292520a30f41e23c0650c91902b8560ab1542a4538a60f61e83c8780d019c3305e0ba1702d85a0b21602b8560aa0fc1e0350680cc1802f05a0841001e03a0700d8190260440800f)]
theorem table5_0 : correct roots z5.1 d5_0 k5_0 = true := by decide +kernel
theorem single5_0 : fast roots z5.1 z5.2 d5_0 k5_0 1 = true := by decide +kernel
def q5_0 := quick z5.1 z5.2 d5_0 k5_0 2
theorem step5_0_0 : (pairRows.take 40).all q5_0 = true := by decide +kernel
theorem step5_0_1 : ((pairRows.drop 40).take 40).all q5_0 = true := by decide +kernel
theorem step5_0_2 : (((pairRows.drop 40).drop 40).take 40).all q5_0 = true := by decide +kernel
theorem step5_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q5_0 = true := by decide +kernel
theorem double5_0 : fast roots z5.1 z5.2 d5_0 k5_0 2 = true := by
  change pairRows.all q5_0 = true
  apply joinRows 40 step5_0_0
  apply joinRows 40 step5_0_1
  apply joinRows 40 step5_0_2
  exact step5_0_3
theorem checked5_0 : check roots z5.1 z5.2 d5_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table5_0 single5_0 double5_0
theorem pass5 : certify roots z5.1 z5.2 d5_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked5_0,Bool.and_self]
  · decide +kernel
theorem ready5 : ready (base roots) (OddTwo.Small.colour z5.1) z5.2 := word lab tri pass5
def z6 : ℕ × Shade := ((recBits% 11 0xd2292524605c06808e0d1122042282504204284504a01112204288410620a304600a1114188308520a0120230300540a41402702c0540a00d), 5)
def d6_0 : Data := ⟨![[(6, 1), (5, 7), (8, 2), (2, 4), (1, 6)], [(0, 3), (7, 7), (8, 1), (6, 0), (4, 2)], [(5, 1), (2, 8), (3, 0), (7, 6), (8, 3)], [(8, 7), (7, 4), (6, 2), (4, 8), (3, 3)]], ![[[34]], [[80], [129], [80, 129]], [[12], [12, 130]], [[80], [80, 130]]]⟩
def k6_0 : Cache := ![(recBits% 11 0x343685d0aa1342283505558aad552a9550a614aa9451aa3145a8a512a2143a8632864cc91582ac554a694c296520a39461e83cc790f019832c640ac1542a4540a714a1ec3d0790f01a0330650c81742e05b0b215c2b0550800f81e8350680c81883005e0b81682003e0780e81b0320480800f),(recBits% 11 0x68750da1742a84d08a0cab155aaa550a5d4b29451ca3546289510648c81582ac554a714c296528a494728c3cc790f1196328648c815c2b4560ab1542a4538a60f61e83c8780ce198328640ba16c2d0580ae1582003f07a0f01b0350680c81883005e0b81102003e0780e81c03604808810),(recBits% 11 0x686d0ca1542283d06a0aab154aa8530a594a28c516a2944a8750c650c9992322640ab9562a8538a694c296528a494728c514798f21e2330658c915c2b4560ab1522a05307c0f21e0340670cc1902f05d0b816c2c8580ae1582a84007e0d81a8330640c41802d0440840f01d03806c0c8130240440800f),(recBits% 11 0xd0ea1942e84d08a0f41955aaa550a614ba9451aa3145289510a1d4299432255caa95429c534a594a292520a31451e43c4780cb192320570ad1582a8548a814e2985287a0f21e0340660ca1902f05c0b61682c8570aa0fc1f03d0780d41a03305e0b8168220420800f81e03a0700d81a0260480800f)]
theorem table6_0 : correct roots z6.1 d6_0 k6_0 = true := by decide +kernel
theorem single6_0 : fast roots z6.1 z6.2 d6_0 k6_0 1 = true := by decide +kernel
def q6_0 := quick z6.1 z6.2 d6_0 k6_0 2
theorem step6_0_0 : (pairRows.take 40).all q6_0 = true := by decide +kernel
theorem step6_0_1 : ((pairRows.drop 40).take 40).all q6_0 = true := by decide +kernel
theorem step6_0_2 : (((pairRows.drop 40).drop 40).take 40).all q6_0 = true := by decide +kernel
theorem step6_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q6_0 = true := by decide +kernel
theorem double6_0 : fast roots z6.1 z6.2 d6_0 k6_0 2 = true := by
  change pairRows.all q6_0 = true
  apply joinRows 40 step6_0_0
  apply joinRows 40 step6_0_1
  apply joinRows 40 step6_0_2
  exact step6_0_3
theorem checked6_0 : check roots z6.1 z6.2 d6_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table6_0 single6_0 double6_0
theorem pass6 : certify roots z6.1 z6.2 d6_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked6_0,Bool.and_self]
  · decide +kernel
theorem ready6 : ready (base roots) (OddTwo.Small.colour z6.1) z6.2 := word lab tri pass6
def z7 : ℕ × Shade := ((recBits% 11 0xe42a4124e05409811015c138044284908a10416819029432224288490620a410510a1112214420610c01482884a090110150260480640c016), 2)
def d7_0 : Data := ⟨![[(2, 1), (7, 3), (6, 0), (3, 7), (8, 5)], [(3, 8), (5, 4), (7, 1), (8, 6), (4, 7)], [(8, 3), (1, 1), (5, 7), (6, 4), (7, 0)], [(0, 8), (2, 5), (6, 3), (5, 1), (8, 0)]], ![[[12], [132]], [[40], [17, 40], [40, 132]], [[258]], [[33], [12, 33]]]⟩
def k7_0 : Cache := ![(recBits% 11 0x68650ba1542283d06a0aab1552a8530a594728d518a2944a8850ea14ca193322640ac1572aa538a694b294524a31451e83cc788f0198328648c815c2b4560ab1542a4540a714a1f03d0780d019c330650ba1702d85a0b21602b8560800f41b0340660c81782e05a0881082003a0700d81a0260480800f),(recBits% 11 0x68650ba1542683d06a0aab155aa952ea554a28e51aa2d44a8650a64cc91912b055cab1552a8538a614b294520a394628a3cc790f0198328570ad1582a8548a814e2943d87a0f2198328640ba1702d85a0b01582a84007e0f81e83606a0d01883005e0b81102104007c0f01d03806c0c8130240440800f),(recBits% 11 0x68750da1342283d06556aa954aa852ea554a28d518a294428750ca14ca192322640ac1562aa550a714c294524a31451e63c4780cc196324640ae15a2a8548a814c1f03d87a0f21a0338660ca1902f05d0b81682c8580ae1541f83e07a0f01b0340640c41802f05c0b4110210400740d81a0320480880f),(recBits% 11 0xd0da1942e85508a0f419562ab554aa55429852ea594a28e51aa3145a89510a1d43194326644ac1572a8538a694b294524a41461e43c4780cc194324640ae1582ac550a914c1f03d8790f01a0338660c81782e85c0b41642b85607e0f81e03606a0d0198320620c0178220420780e81c03604808810)]
theorem table7_0 : correct roots z7.1 d7_0 k7_0 = true := by decide +kernel
theorem single7_0 : fast roots z7.1 z7.2 d7_0 k7_0 1 = true := by decide +kernel
def q7_0 := quick z7.1 z7.2 d7_0 k7_0 2
theorem step7_0_0 : (pairRows.take 40).all q7_0 = true := by decide +kernel
theorem step7_0_1 : ((pairRows.drop 40).take 40).all q7_0 = true := by decide +kernel
theorem step7_0_2 : (((pairRows.drop 40).drop 40).take 40).all q7_0 = true := by decide +kernel
theorem step7_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q7_0 = true := by decide +kernel
theorem double7_0 : fast roots z7.1 z7.2 d7_0 k7_0 2 = true := by
  change pairRows.all q7_0 = true
  apply joinRows 40 step7_0_0
  apply joinRows 40 step7_0_1
  apply joinRows 40 step7_0_2
  exact step7_0_3
theorem checked7_0 : check roots z7.1 z7.2 d7_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table7_0 single7_0 double7_0
theorem pass7 : certify roots z7.1 z7.2 d7_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked7_0,Bool.and_self]
  · decide +kernel
theorem ready7 : ready (base roots) (OddTwo.Small.colour z7.1) z7.2 := word lab tri pass7
def batch : Palette := [z4, z5, z6, z7]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready4
  · exact ready5
  · exact ready6
  · exact ready7
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B4
