module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B44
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

def z44 : ℕ × Shade := ((recBits% 11 0xe42c8308a1041381302202300504a05402214408490820f2864c884905208304500911202284488610818830860094120230250300580a814), 1)
def d44_0 : Data := ⟨![[(8, 4), (2, 2), (6, 6), (4, 3), (1, 7)], [(3, 6), (8, 7), (1, 4), (7, 2), (5, 8)], [(8, 2), (7, 4), (2, 6), (6, 7), (0, 0)], [(7, 0), (3, 8), (6, 5), (0, 6), (5, 4)]], ![[[66], [258], [17, 66]], [[34], [160], [10, 160]], [[5]], [[33], [10, 33], [33, 136]]]⟩
def k44_0 : Cache := ![(recBits% 11 0x69652ba554a68c517a2d43285d09a1141e833c4786f05e0323644c85902ac554aa55429852ea594a194322640a694a292518a28f41e43c0660cb194324640b816c2d0568ab1542a4540a714c2943d0790f01a0330640b816c2d0590ae1581a8340660c81883005e0b41082003c0700d819),(recBits% 11 0x1a594ae95517a2d4528750da1542684507a0af11e13c1780c89902ac554aa54c29652aa50c9992322640a714b294524a414728c514790f11e032c650c916e2d85a8b415a2ac540a714c2943e07b0f41a0338660ca1902f05d0b61682c8580ac1541b0350660c41782e0440840f81e03a0700d819),(recBits% 11 0x69652ba554a68c517a2b43a86d0ca1742283d06788f09e0324644c81562ab554aa14c297528650c9191320538a614b28e518a28f41e63c8788cc196328648c81702dc5a8b415c2b4558aa15029c530a50f81e83c8780ce1943205e0ba1702d85a0b015c2a8350680cc1903005e0b81102103e0780d019),(recBits% 11 0x1a594ae94518a2f45a8a50ea1b43285d0aa1341e83505788f0de0b23644c85562ab554a614ba9532864cc814e29a52ca514928c514798f21e23c0658ca1902dc5b0b51682b0558aa14c2943e07b0f41e0340670cc1942f05d0b61682b8560aa0d81a8340620bc168220420800f81e03a06c0d019)]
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
def z45 : ℕ × Shade := ((recBits% 11 0x721641c8160a10c1182102a04a815008891021341a50c9810a210418828c2182244458840c4148280450880a4140270340640c016), 0)
def d45_0 : Data := ⟨![[(8, 1), (2, 6), (7, 4), (0, 7), (6, 3)], [(3, 7), (1, 1), (7, 6), (0, 5), (4, 2)], [(8, 5), (1, 4), (4, 1), (5, 7), (6, 2)], [(5, 5), (8, 8), (6, 7), (3, 6), (7, 1)]], ![[[5], [65], [260]], [[136]], [[66], [33, 66], [48, 66]], [[136], [80, 136]]]⟩
def k45_0 : Cache := ![(recBits% 11 0xd2ca574aa94d17a2d43a86d0ca1341e833c3782f0191b21640ab155aa9550a614ba94326648c899029a530a594a28e5147a0f31e43c0660cb194324640b816e2d85a0ae15a2b0558aa15229c5307c0f61e43c0680ce1983205e0ba1702d85a0ae1582a8350680cc1903105e0b8168220400780e819),(recBits% 11 0x695d2aa534628bd16a2b4528750da1542683d06a0af11e1bc1780c9191b21640ab154a9852ea554a193324644c814e298528a494628a3cc788f019832c650c916e2d85a8b415c2b4560aa15229c5287b0f41e4330650c81742e05a0ae1582a83606a0d01882f05c0881082003a06c0d019),(recBits% 11 0xd2ba554a68c517a2d4568750da1942684507a0cf0de13c1780c9191321640ab155aaa552a614ba9652aa50c9991320534a614828e518a28f41e23c0660ca1923205b0b51682b8560aa1522985287c0f61e0340670ca1782e85a0b21602b05506c0d41a0320620c01782e05a0881001e03a0700d819),(recBits% 11 0x1a594aa94518a2f45a8a50ea1942a84d08a0f415e1bc1780c8d91321554aa54ba96528650c999029c534a594928c5147a0f21e2330650c91702dc5b0b515c2b4560a814e2983e07a0f21e0340670cc1942f05d0b816c2d0590b015c2b05506c0d0198320620bc1682204207c0f01d03806c0d019)]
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
def z46 : ℕ × Shade := ((recBits% 11 0x1c85906c0c2184104a08c10810c05802804448851020e2844c89810620a4106189211422444085108180288500941202282a05209c0d814), 0)
def d46_0 : Data := ⟨![[(2, 6), (5, 5), (1, 2), (8, 4), (6, 8)], [(7, 2), (3, 4), (8, 5), (6, 1), (0, 6)], [(1, 3), (7, 8), (2, 2), (0, 5), (5, 6)], [(3, 2), (4, 7), (7, 5), (8, 8), (6, 6)]], ![[[6], [36]], [], [[6], [33], [6, 33]], [[136]]]⟩
def k46_0 : Cache := ![(recBits% 11 0x69652aa534a28c516a2b43a85d0aa1341e83505786f09e0bc0648c8d91320558aad552a9550a614ba9652a648c899029a52ca514828e518a28f31e43c0660cb1943205c0b615c2b4550a915029c5287c0f61e83c8780d019c330650bc1742d0590b01582a83606a0cc1802f05c0b41081f03a0700d81a),(recBits% 11 0x34b295d28a3145e8ad14a1d42e85508a0d415e23c2782c9191321558aad5529852ea594a994324640a714c296528a394628a3d0798f21e23c0660cb1943205c0b716c2d0570ad1582ac550a814e2985287c0f41e0340670cc1943205e0ba16c2d0580ae1581a8340640c01782d0440841001f03c06c0d019),(recBits% 11 0x69652ba554a68c517a2b4528750da1942e84d07a0d415e23c3784c8d91320558aad552a8530a5d4a194326648c899029c534a614b29251ca31451e63c8780cb194324640b716a2d0568ac15629c5307c0f61e83c8780d019c3285e0b816c2c8560aa0d41a0330620bc168220420740d019),(recBits% 11 0x69652aa534628b514a1d43285d0aa1341e83505786f05e0324646c85902ac556a614ba9552864cc919029a530a594a29051ca28f41e43c0660cb1943245c0b716c2d45a0ae15a2b0550a915029c530a50f81ec3d0680ce1983205e0ba1682c8580ae0d41a0330620bc1702204007c0f01d03806c0d019)]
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
def z47 : ℕ × Shade := ((recBits% 11 0x720e40b056021142184104e05404606a0940a20424845081422824c884105208308608c01422804808b10a1442504808c0a4130250340640b014), 1)
def d47_0 : Data := ⟨![[(6, 2), (7, 4), (0, 7), (2, 0), (8, 6)], [(1, 7), (3, 5), (0, 8), (5, 4), (6, 0)], [(3, 8), (8, 2), (7, 5), (2, 3), (5, 0)], [(6, 7), (7, 2), (8, 0), (4, 8), (1, 3)]], ![[[132], [80, 132]], [[34], [24, 34]], [[40], [260], [160, 260]], [[192], [192, 258]]]⟩
def k47_0 : Cache := ![(recBits% 11 0x34ae94d28a2d4568a50da1942a84506a0af11e1bc2646c89902ac556aa95429852864cc919129c534a614b292520a30f41e63c4780cc196328648c81702d85a8b415c2b4560ab1542a4540a60f81e83c8780d01983285e0ba1702d85a0b21602a83606a0d01983005c0b41001f03c0740d019),(recBits% 11 0xd2ca574aa8c517a2b4528750ca1742684506a0af0de0bc0648c8990b20558aad552a8530a5d4b295326648c899029a530a594828c5147a0f21e2330650c81702d85a8b415c2ac548a614a1ec3d0780d019c330650c81782e85c0b21582a83606a0d01883005a0881082003e0740e019),(recBits% 11 0x34b295d2aa3145a8750da1942a84d08a0f415e23c3782c8d90b20558aad54a9852aa50ca193324644c814e29a530a594a29251ca31451e63c8788f01943245b0b51682b4560ab15029c5287b0f41e4340660c81782e85b0b41642c0570ac1541b0350680c41802f05c0881001f03c0740d019),(recBits% 11 0x1a594ae94d18a2b45286d0ba1542684506a0af11e1324646c89902ac556aa95429852ea58ca192322534a614b29051ca30f41e43c4658ca1923205c0b716c2d45a0ac1562a8548a814e2943e0790f01a0330640b816c2d0590ae1582a8350680c81883005e0b81682104007c0f01d03806c0d019)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B44
