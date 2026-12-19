module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B8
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

def z8 : ℕ × Shade := ((recBits% 11 0x390b205229232420540981101a02b83444885092114208250420428450484105184304600a01142243185108a110190300520981282403405c0700c), 6)
def d8_0 : Data := ⟨![[(1, 8), (8, 1), (5, 4), (7, 2), (6, 7)], [(3, 0), (5, 2), (6, 5), (7, 4), (8, 8)], [(8, 2), (4, 4), (3, 3), (2, 1), (7, 0)], [(5, 5), (6, 3), (8, 0), (4, 1), (0, 4)]], ![[[66], [258]], [], [[20], [20, 130]], [[17], [33], [33, 66]]]⟩
def k8_0 : Cache := ![(recBits% 11 0xd0da1942684507a0aab1552a9550a594aa9451ca3145a8950ea14c9992322640ab9562aa550a694c28e518a28f31e23c0660cb1902b8568ab1522a0530a50f81ec3d0790d0198328640bc1742e05b0b21602b8560aa1001f83e07a0f01b0340660c01782e05a0881081f03a0700d81a02604808810),(recBits% 11 0xd0da1942e85508a0f41a82aac554aa54c29652aa514728c516a2944a8750ca14ca193322640ac1572aa538a694b294524a41451e83cc790f019832c650ae15a2b0550a915029c3d87a0f21a0338660c81782e85c0b61642c0570ac1542003f07a0d81a8340620c01782e0440800f81e03806c0d0190260480800f),(recBits% 11 0x1a1d4368650ba1342283d06556aa55429652aa5146a8b514a1d4328532864cc91902ac554aa14e29852ca514929051ca30f41e63c8780cc192320570ad1582ac550a814e2985287c0f61e0340660ba1702d0590b01542003d0780d81a8330620c01702d0440800f01d0360680c8130240440800f),(recBits% 11 0xd0ea1b42e85508a0d415562ab554aa55429852ea594aa9451ca354628a50ea1942994324640ac1572a8538a614a29051ca28f41e43c4660ca1922b8568ac1562a05307c0f41e43c0680cc1943205e0b61682b8550800fc1f03d06c0d41a0330640c01782e05a0841001f03c0700d81a03204808810)]
theorem table8_0 : correct roots z8.1 d8_0 k8_0 = true := by decide +kernel
theorem single8_0 : fast roots z8.1 z8.2 d8_0 k8_0 1 = true := by decide +kernel
def q8_0 := quick z8.1 z8.2 d8_0 k8_0 2
theorem step8_0_0 : (pairRows.take 40).all q8_0 = true := by decide +kernel
theorem step8_0_1 : ((pairRows.drop 40).take 40).all q8_0 = true := by decide +kernel
theorem step8_0_2 : (((pairRows.drop 40).drop 40).take 40).all q8_0 = true := by decide +kernel
theorem step8_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q8_0 = true := by decide +kernel
theorem double8_0 : fast roots z8.1 z8.2 d8_0 k8_0 2 = true := by
  change pairRows.all q8_0 = true
  apply joinRows 40 step8_0_0
  apply joinRows 40 step8_0_1
  apply joinRows 40 step8_0_2
  exact step8_0_3
theorem checked8_0 : check roots z8.1 z8.2 d8_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table8_0 single8_0 double8_0
theorem pass8 : certify roots z8.1 z8.2 d8_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked8_0,Bool.and_self]
  · decide +kernel
theorem ready8 : ready (base roots) (OddTwo.Small.colour z8.1) z8.2 := word lab tri pass8
def z9 : ℕ × Shade := ((recBits% 11 0x1c8590690d2092502603404704e0110a1341282102143220418829041442845008810e1802884a092120230320620ac0d01802a0500700d), 1)
def d9_0 : Data := ⟨![[(0, 2), (7, 7), (6, 4), (5, 3), (2, 0)], [(1, 4), (5, 6), (8, 7), (4, 5), (6, 2)], [(4, 3), (8, 8), (7, 0), (3, 4), (6, 6)], [(8, 0), (2, 7), (5, 2), (3, 5), (7, 4)]], ![[[5], [65], [48, 65]], [[18], [258], [48, 258]], [[80], [9, 80], [80, 136]], [[40], [136]]]⟩
def k9_0 : Cache := ![(recBits% 11 0x68750da1942e84d08a0f419562ab554a5d4b29451ca3145289510a1cca193322640ab9552a8534a594a292520790f11e0330650c815c2b0558aa15229c5307c0f61e83c8780ce1983285e0ba1702d0590b01581f83e07a0f01b0350680cc1903005e0b81082003e0780d81a02604808810),(recBits% 11 0xd0da1742683505556aa954aa8530a5d4b295528a3946a8c516a254428750ca14c919132055cab1552a8534a614b290518a28f41e43c0660cb1902b8568ac1522a0538a50f81e83c8780cc1943205e0b61642b8560800fc1f03c06c0d41a0330620c01782e05a0881001f03a0700d81a03204c09011),(recBits% 11 0x68750da1942a84d08a0f415562a9550a614ba9451ca3545a89510a194299332455cab1552a8534a594a29051ca31451e83cc788cc194324640ae15a2b0558aa1522a0538a50f81e83c8680ce1983285e0ba1702d8590ae1581f03d0780d81a0320620b8168220420800f81e03a0700d81a0240440800f),(recBits% 11 0x68750da1742683d06552aa14ba96528a354628b514a2143a8650a650c9992322640ac1572ac550a714d29852ca494828e5147a0f31e2330640ae15a2ac550a91502985287c0f41e43c0680ce1902f05d0b81682c0570ac1542003e0780d81a0330640c41782e0440800f01d03806c0c8130240440800f)]
theorem table9_0 : correct roots z9.1 d9_0 k9_0 = true := by decide +kernel
theorem single9_0 : fast roots z9.1 z9.2 d9_0 k9_0 1 = true := by decide +kernel
def q9_0 := quick z9.1 z9.2 d9_0 k9_0 2
theorem step9_0_0 : (pairRows.take 40).all q9_0 = true := by decide +kernel
theorem step9_0_1 : ((pairRows.drop 40).take 40).all q9_0 = true := by decide +kernel
theorem step9_0_2 : (((pairRows.drop 40).drop 40).take 40).all q9_0 = true := by decide +kernel
theorem step9_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q9_0 = true := by decide +kernel
theorem double9_0 : fast roots z9.1 z9.2 d9_0 k9_0 2 = true := by
  change pairRows.all q9_0 = true
  apply joinRows 40 step9_0_0
  apply joinRows 40 step9_0_1
  apply joinRows 40 step9_0_2
  exact step9_0_3
theorem checked9_0 : check roots z9.1 z9.2 d9_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table9_0 single9_0 double9_0
theorem pass9 : certify roots z9.1 z9.2 d9_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked9_0,Bool.and_self]
  · decide +kernel
theorem ready9 : ready (base roots) (OddTwo.Small.colour z9.1) z9.2 := word lab tri pass9
def z10 : ℕ × Shade := ((recBits% 11 0x390690d2092502a0438270088910a0b40c81502111214410610c1180224438600a41442484808c1101982a0520a01301802a0500700d), 0)
def d10_0 : Data := ⟨![[(5, 1), (7, 3), (6, 7), (0, 2), (8, 6)], [(7, 4), (6, 6), (8, 1), (4, 8), (3, 2)], [(2, 7), (8, 8), (5, 6), (3, 5), (7, 1)], [(4, 4), (8, 7), (2, 5), (6, 8), (5, 3)]], ![[[65], [129], [65, 136]], [[24], [136], [24, 66]], [[12], [136]], [[48], [12, 48], [48, 68]]]⟩
def k10_0 : Cache := ![(recBits% 11 0xd0da1942e85507a0d41555aaa550a614ba96528a3946a8c514a2542994326644c81582aa550a714d296528a49461e83cc788cc196328648ae1582ac548a714c1f03d87a0f219c330650c81782e85c0b41642b8560aa1001f83e07a0f01b0350660c81882f05c0b41102104007c0e81b0320440800f),(recBits% 11 0xd0ea1b42e85509a1141a82aab554a614ba9652aa394628b512a2143a86328648c81572ac550a714d298524a41451e83c8788f0196328648c815a2b0558aa15229c530a50f21e0340660c81782e05b0b41642b8560aa0f81e83c06a0d0198320600bc1702204207c0f01d03806c0d0190260480880f),(recBits% 11 0x1a1d43285509a1141e82aa9550a5d4b29551aa314528850ea18ca193324644c81582ae558aa94e29a530a594a29051ca31451e83cc788cc192320570ad1562a8548a814a1e83c8780d019c3285e0ba1702d85a0b215c2b0550800f81b0340660c41782e05a0841001f03a0700d81a0260480800f),(recBits% 11 0x68750da1542684507a0aab155aaa552aa14c29752aa514728c516a2944a8850ea14ca192322560aa95429c530a594928e518a28f31e432c650c91902b4560ab15429c530a50f81ec3d0790d019c3285d0b816c2c8580ac1001e83c06c0d41a0320620c01782e0440840f81e0380680c8130240440800f)]
theorem table10_0 : correct roots z10.1 d10_0 k10_0 = true := by decide +kernel
theorem single10_0 : fast roots z10.1 z10.2 d10_0 k10_0 1 = true := by decide +kernel
def q10_0 := quick z10.1 z10.2 d10_0 k10_0 2
theorem step10_0_0 : (pairRows.take 40).all q10_0 = true := by decide +kernel
theorem step10_0_1 : ((pairRows.drop 40).take 40).all q10_0 = true := by decide +kernel
theorem step10_0_2 : (((pairRows.drop 40).drop 40).take 40).all q10_0 = true := by decide +kernel
theorem step10_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q10_0 = true := by decide +kernel
theorem double10_0 : fast roots z10.1 z10.2 d10_0 k10_0 2 = true := by
  change pairRows.all q10_0 = true
  apply joinRows 40 step10_0_0
  apply joinRows 40 step10_0_1
  apply joinRows 40 step10_0_2
  exact step10_0_3
theorem checked10_0 : check roots z10.1 z10.2 d10_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table10_0 single10_0 double10_0
theorem pass10 : certify roots z10.1 z10.2 d10_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked10_0,Bool.and_self]
  · decide +kernel
theorem ready10 : ready (base roots) (OddTwo.Small.colour z10.1) z10.2 := word lab tri pass10
def z11 : ℕ × Shade := ((recBits% 11 0x1c859069149380d011c0a214408210314128044888910214420820c2180280450890a0128230450880c81802a0520a0138190300580a80d), 0)
def d11_0 : Data := ⟨![[(8, 2), (3, 6), (7, 5), (1, 8), (5, 4)], [(2, 4), (8, 3), (5, 7), (3, 2), (6, 8)], [(5, 3), (2, 2), (8, 1), (7, 7), (4, 8)], [(8, 7), (4, 2), (0, 3), (6, 6), (7, 8)]], ![[[34], [34, 257]], [[68], [68, 136]], [[20], [20, 136]], [[17], [80]]]⟩
def k11_0 : Cache := ![(recBits% 11 0x68750ca1742684506558aad5429852ea554a28e516a294428650a650c9992322640ac1572ac554aa14e296528a494828e518a28f31e23c0658ca1902b0550a814e2985287c0f61e83c0680ce198328640b816c2d0590b015c2b0550800fc1e0360680c81882f05a0881001f03c0740e01b03204c08810),(recBits% 11 0x1a1d4368650aa1342283d05558aa95429852ea594aa8e51aa3145a8a512a2143a86326648c81572aa534a614b294520a394628a3d0798f11e0330648c815c2b4558aa1522a0530a50f81e83c8780d019c330650bc1742e05b0b21602b0550800f81e8360660c81782e05a0881082003a0700d81a0260440800f),(recBits% 11 0x68750da1742a84d08a0d415562aa552a614b29451ca2d4528950ea1942993324644ac1562a8538a694c296528a494828c514798f21e2330658c915c2b4560ab1522a0538a60f61e83c8780ce1902e85c0b61682b8560aa1001f83e0780d81a0330640c01782e05a0881082003a0700d8190260480880f),(recBits% 11 0x68750da1942e84d08a0caad54aa852ea594aa9451aa3145a8a510a1942994320560ab15529c530a594a292518a28f41e63c8780cc196328648c815c2b0558aa1522a0530a50f81ec3d0780d019c330640bc1742e05a0b21602003f07c0f41e03606a0d01983005c0b41102103e0780e81a03204c0900f)]
theorem table11_0 : correct roots z11.1 d11_0 k11_0 = true := by decide +kernel
theorem single11_0 : fast roots z11.1 z11.2 d11_0 k11_0 1 = true := by decide +kernel
def q11_0 := quick z11.1 z11.2 d11_0 k11_0 2
theorem step11_0_0 : (pairRows.take 40).all q11_0 = true := by decide +kernel
theorem step11_0_1 : ((pairRows.drop 40).take 40).all q11_0 = true := by decide +kernel
theorem step11_0_2 : (((pairRows.drop 40).drop 40).take 40).all q11_0 = true := by decide +kernel
theorem step11_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q11_0 = true := by decide +kernel
theorem double11_0 : fast roots z11.1 z11.2 d11_0 k11_0 2 = true := by
  change pairRows.all q11_0 = true
  apply joinRows 40 step11_0_0
  apply joinRows 40 step11_0_1
  apply joinRows 40 step11_0_2
  exact step11_0_3
theorem checked11_0 : check roots z11.1 z11.2 d11_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table11_0 single11_0 double11_0
theorem pass11 : certify roots z11.1 z11.2 d11_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked11_0,Bool.and_self]
  · decide +kernel
theorem ready11 : ready (base roots) (OddTwo.Small.colour z11.1) z11.2 := word lab tri pass11
def batch : Palette := [z8, z9, z10, z11]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready8
  · exact ready9
  · exact ready10
  · exact ready11
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B8
