module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B16
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z16 : ℕ × Shade := ((recBits% 11 0xe02c03802a154094328209c0980cc4988ac3444821029802164188290412424045089110218428620c21802804a0620a81482402a0500700c), 1)
def d16_0 : Data := ⟨![[(8, 0), (6, 4), (1, 3), (5, 2), (7, 5)], [(5, 4), (3, 5), (6, 3), (4, 2), (2, 7)], [(5, 0), (2, 4), (3, 8), (7, 3), (4, 6)], [(6, 2), (8, 6), (7, 0), (0, 8), (4, 3)]], ![[[258], [136, 258]], [[12], [24], [36]], [[136], [17, 136], [33, 136]], [[17], [129], [17, 258]]]⟩
def k16_0 : Cache := ![(recBits% 11 0x1f07e0bc0d18a2f45a8ad0ea1742684507556aa95428d516a2943a8650a790f11e02d85acb514e29a528a494828e5145b0b51682b8558aa15229c530a50f81ec3d0790f01a0338660ca1902f05d0b41642c0570ac1001f03d0780d81a8330640c41802f05c0b41102103e0740e01a0320480800f),(recBits% 11 0x3e0fc1781f0145e8b515a2943a8650ba1542684507a0cab155aaa51ca354628b514a2543a8650a790f19e12d85acb414e29a52ca514828c5145b8b615a2b0558a915029c5307a0f0198328640bc1702d8590ae1582a83e0780d81a8340640c41802f05a0841001f03c0700d0190260480880f),(recBits% 11 0xf84f05e07c0518a2f4528750da1942e85509a1141e82aac550a394628b514a2543a8650a790f19e23c25b0b596929c534a594a292520a394628a2e05b8b615c2b4560ab15029c5307b0f21e0338660c81742e05a0b015c2b04007e0f01a8330640c41802e05a0881082003a06c0c8130240440800f),(recBits% 11 0xf84f07e028c516a2943a86d0ca1341e82aac556aa55428e51aa2d4528950c790f19e23c25b0b596929c530a594928e5185c0b716c2d45a0ae15a2b0558aa15229c5287b0f41e43c0670cc1943205d0b816c2d0560aa1001f83e07a0d81a8340640c41782e05a0881081f03c06c0d0190260440800f)]
theorem table16_0 : correct roots z16.1 d16_0 k16_0 = true := by decide +kernel
theorem single16_0 : fast roots z16.1 z16.2 d16_0 k16_0 1 = true := by decide +kernel
def q16_0 := quick z16.1 z16.2 d16_0 k16_0 2
theorem step16_0_0 : (pairRows.take 40).all q16_0 = true := by decide +kernel
theorem step16_0_1 : ((pairRows.drop 40).take 40).all q16_0 = true := by decide +kernel
theorem step16_0_2 : (((pairRows.drop 40).drop 40).take 40).all q16_0 = true := by decide +kernel
theorem step16_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q16_0 = true := by decide +kernel
theorem double16_0 : fast roots z16.1 z16.2 d16_0 k16_0 2 = true := by
  change pairRows.all q16_0 = true
  apply joinRows 40 step16_0_0
  apply joinRows 40 step16_0_1
  apply joinRows 40 step16_0_2
  exact step16_0_3
theorem checked16_0 : check roots z16.1 z16.2 d16_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table16_0 single16_0 double16_0
theorem pass16 : certify roots z16.1 z16.2 d16_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked16_0,Bool.and_self]
  · decide +kernel
theorem ready16 : ready (base roots) (OddTwo.Small.colour z16.1) z16.2 := word lab tri pass16
def z17 : ℕ × Shade := ((recBits% 11 0x1c05802a141182102a04c0680b01188ac158088d0520640a608c0980240424841062082484808910c188300520a2140240470640c4150290500940d814), 5)
def d17_0 : Data := ⟨![[(8, 1), (2, 4), (6, 8), (4, 0), (5, 6)], [(3, 3), (4, 6), (8, 8), (5, 1), (7, 0)], [(0, 3), (6, 0), (7, 1), (5, 8), (8, 2)], [(4, 2), (7, 7), (6, 6), (2, 0), (3, 4)]], ![[], [[136], [18, 136]], [], [[12], [20], [20, 72]]]⟩
def k17_0 : Cache := ![(recBits% 11 0x7c2783f05e068c517a2d4368650ba1342283d06558aad54aa851ca354628a510a1d432853c6784f016c2d65a4a714d296528a494828c5145b8b61682b4560ab1542a0538a50f81e83c8780d01983205e0b816c2c8560aa0fc1f03c06c0d41a0330640c41802f05c0b41102103c0740e01b0260440800f),(recBits% 11 0x7c1f81f014628bd15a1d43685509a1141a82aab552a354628b514a2143a853c8788f09e02d85a8b494e29a530a594929051ca31451702d85a8b415c2b0558aa15229c530a50f81ec3d0680ce1983205e0b81682c8580aa1001f83e06c0d41a0330620c01782e0440840f81e03a06c0d0190240440800f),(recBits% 11 0xf83f03e028bd16a2b4368650ba1542283d06558aa55428e51aa2d45289510a18f21e23c05b0b596829c534a614929051c5c0b616a2d0560ab1542a4538a60f81ec3d0790f01a0338660ca1902f05d0b61682c8570ac1001f83e07a0f01b0350680cc1903005e0b81102003e0780e81c03404c09011),(recBits% 11 0x1f09e0fc1780a3145a8ad14a1d43685d0aa1342283d05556aa95428d518a2944a8850a790f19e02d65a4b414e29a52ca5149290518a28b816c2d45a0ae15a2b0558a814e2985287b0f41e4340660bc1742e05b0b21602b85607a0f01a8340640c01782e0440800f81e03a06c0d0190260440800f)]
theorem table17_0 : correct roots z17.1 d17_0 k17_0 = true := by decide +kernel
theorem single17_0 : fast roots z17.1 z17.2 d17_0 k17_0 1 = true := by decide +kernel
def q17_0 := quick z17.1 z17.2 d17_0 k17_0 2
theorem step17_0_0 : (pairRows.take 40).all q17_0 = true := by decide +kernel
theorem step17_0_1 : ((pairRows.drop 40).take 40).all q17_0 = true := by decide +kernel
theorem step17_0_2 : (((pairRows.drop 40).drop 40).take 40).all q17_0 = true := by decide +kernel
theorem step17_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q17_0 = true := by decide +kernel
theorem double17_0 : fast roots z17.1 z17.2 d17_0 k17_0 2 = true := by
  change pairRows.all q17_0 = true
  apply joinRows 40 step17_0_0
  apply joinRows 40 step17_0_1
  apply joinRows 40 step17_0_2
  exact step17_0_3
theorem checked17_0 : check roots z17.1 z17.2 d17_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17_0 single17_0 double17_0
theorem pass17 : certify roots z17.1 z17.2 d17_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked17_0,Bool.and_self]
  · decide +kernel
theorem ready17 : ready (base roots) (OddTwo.Small.colour z17.1) z17.2 := word lab tri pass17
def z18 : ℕ × Shade := ((recBits% 11 0x700e00a85506a04a182504605c04584b0511220410814c0980246424831041262284308510818829050092120238300540a4128240340640c016), 3)
def d18_0 : Data := ⟨![[(4, 2), (5, 0), (0, 6), (8, 5), (6, 4)], [(7, 8), (6, 6), (3, 0), (2, 2), (4, 1)], [(8, 4), (1, 5), (4, 0), (5, 1), (7, 7)], [(3, 7), (7, 4), (5, 5), (8, 0), (6, 1)]], ![[[65]], [[12], [72], [20, 72]], [[34], [130], [24, 130]], [[136], [136, 257]]]⟩
def k18_0 : Cache := ![(recBits% 11 0xf84f05e07c0518a2b4528750ca1742a84d06a0aab1552a9550a3946a8c516a2944a8850c78cf11e02d65a8b496829a530a594628a2e05b8b61682b4560aa1522a05287b0f41e4340660ca1782e85c0b61642c0560800fc1f03d0780d81a8330640c41802e05a0881082003e0780e01a03204c0900f),(recBits% 11 0x1f09e0fc1781a3145a8a50ea1b43285d08a0f41a82aac556aa546a8c516a2543a863c878cf11e02d85aca714c294524a414728a2e05b0b515c2b4560ab1542a4540a714c2943d8790f0198328640ba1702d85a0b015c2b03d0780d81a8320620c01702d0440800f81e03a06c0d0190260480800f),(recBits% 11 0x1f07e0bc0d18a2f45a8ad0ea1b43284d07a0caad552a8518a294428750ca14f21e23c2780b616b2d45a4b414e29a530a514929051ca28b816c2d45a0ae15829c530a50f81ec3c8680ce1902f05d0b41642c0560aa1001f03d0780d81a8340640c41802f05c0b41082003c0740e01b03404c0900f),(recBits% 11 0x7c2782f014628b515a2943a8650ba1541e83505558aad46a8c514a254428750a78cf09e02d65a8b494d29852ca514828c5145c0b716a2d0570ad1542a4540a60f81ec3d0680ce1943205e0ba1702d85a0b21602b8560aa0fc1f03d06c0d41a0330620c01782e0440841001f03a0700d8190260440800f)]
theorem table18_0 : correct roots z18.1 d18_0 k18_0 = true := by decide +kernel
theorem single18_0 : fast roots z18.1 z18.2 d18_0 k18_0 1 = true := by decide +kernel
def q18_0 := quick z18.1 z18.2 d18_0 k18_0 2
theorem step18_0_0 : (pairRows.take 40).all q18_0 = true := by decide +kernel
theorem step18_0_1 : ((pairRows.drop 40).take 40).all q18_0 = true := by decide +kernel
theorem step18_0_2 : (((pairRows.drop 40).drop 40).take 40).all q18_0 = true := by decide +kernel
theorem step18_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q18_0 = true := by decide +kernel
theorem double18_0 : fast roots z18.1 z18.2 d18_0 k18_0 2 = true := by
  change pairRows.all q18_0 = true
  apply joinRows 40 step18_0_0
  apply joinRows 40 step18_0_1
  apply joinRows 40 step18_0_2
  exact step18_0_3
theorem checked18_0 : check roots z18.1 z18.2 d18_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table18_0 single18_0 double18_0
theorem pass18 : certify roots z18.1 z18.2 d18_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked18_0,Bool.and_self]
  · decide +kernel
theorem ready18 : ready (base roots) (OddTwo.Small.colour z18.1) z18.2 := word lab tri pass18
def z19 : ℕ × Shade := ((recBits% 11 0xd4394304a08c0a8110198931058088910a0b40a810c11812424808510620a4104908a112220438620a2140250490640c41802804c0900a00d), 4)
def d19_0 : Data := ⟨![[(7, 2), (5, 5), (8, 7), (6, 0), (2, 8)], [(5, 3), (4, 2), (8, 1), (3, 0), (0, 6)], [(8, 3), (3, 8), (4, 7), (5, 0), (6, 2)], [(6, 1), (1, 3), (2, 2), (4, 5), (7, 7)]], ![[[384], [33, 384]], [[17]], [[72], [17, 72], [34, 72]], [[20], [20, 65]]]⟩
def k19_0 : Cache := ![(recBits% 11 0x3e13c0d17a2b4528750da1542684506a0aab155aaa552a354628b512a2143a863c8788f016c2d45a4b414e29852ca514928c5145b8b61682b8568aa15029c5287c0f61e83c8780ce198328640bc1742e05b0b41642b8560aa0fc1e83c06c0d41a0330640c41802f05a0800f81e03806c0d01902604808810),(recBits% 11 0xf84f03e028bd15a2943a86d0ba1542283505554aa55428e51aa3145a8a510a1d431e33c4784b616a2d2538a694c296528a414728c5145c0b716c2d4570ad1582ac540a714c1f03d0780d019c3305d0b81682b8550800f81e83c06c0cc1902f05c0b41102003e0780e01a0320480880f),(recBits% 11 0x7c2782f034628bd16a2b43a86d0ca1742684507a0cab155aaa550a3946a8c514a254428750c788f09e02d65a8a694c296528a414628a2e05b0b51682b8558aa15229c5287c0f61e0340670ca1782e85b0b41642b0550800fc1e03606a0d0190310600bc1682204007c0f01d03806c0d0190240440800f),(recBits% 11 0x3e0fc1781f014628bd15a2943a8650aa1342283d06a0aaad552a9550a354628a510a1d429e43c6788f096c2d65a8a714d298520a39461702dc5a8b415a2b0550a915029c530a50f81e83c8780d01902f05c0b41642b8560aa0fc1e83c06c0d41a03105e0b8168220420780e81c03404c0900f)]
theorem table19_0 : correct roots z19.1 d19_0 k19_0 = true := by decide +kernel
theorem single19_0 : fast roots z19.1 z19.2 d19_0 k19_0 1 = true := by decide +kernel
def q19_0 := quick z19.1 z19.2 d19_0 k19_0 2
theorem step19_0_0 : (pairRows.take 40).all q19_0 = true := by decide +kernel
theorem step19_0_1 : ((pairRows.drop 40).take 40).all q19_0 = true := by decide +kernel
theorem step19_0_2 : (((pairRows.drop 40).drop 40).take 40).all q19_0 = true := by decide +kernel
theorem step19_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q19_0 = true := by decide +kernel
theorem double19_0 : fast roots z19.1 z19.2 d19_0 k19_0 2 = true := by
  change pairRows.all q19_0 = true
  apply joinRows 40 step19_0_0
  apply joinRows 40 step19_0_1
  apply joinRows 40 step19_0_2
  exact step19_0_3
theorem checked19_0 : check roots z19.1 z19.2 d19_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table19_0 single19_0 double19_0
theorem pass19 : certify roots z19.1 z19.2 d19_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked19_0,Bool.and_self]
  · decide +kernel
theorem ready19 : ready (base roots) (OddTwo.Small.colour z19.1) z19.2 := word lab tri pass19
def batch : Palette := [z16, z17, z18, z19]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready16
  · exact ready17
  · exact ready18
  · exact ready19
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B16

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B20
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z20 : ℕ × Shade := ((recBits% 11 0x1c03506a04a282102a04c0880d01189ac258288910a204148210212021441882892120224440850c41802884808c1142202904e0680c816), 1)
def d20_0 : Data := ⟨![[(7, 3), (3, 6), (4, 0), (5, 7), (8, 8)], [(1, 8), (7, 0), (2, 7), (0, 3), (6, 2)], [(4, 8), (8, 6), (6, 7), (2, 3), (7, 4)], [(4, 4), (5, 8), (3, 3), (8, 0), (6, 5)]], ![[[136]], [[3], [3, 20]], [], [[24], [96], [24, 96]]]⟩
def k20_0 : Cache := ![(recBits% 11 0x1f07e0bc0d17a2d4568a50ca1742a84507a0d415562aa51ca354628b512a2143a863c8784f016c2d65a8b414e29a530a594a292520a39451702d85a8b415c2b0558a914e2985287c0f61e0340670ca1902f05d0b61682c8560aa1001f83c06c0d41a0320600bc168220420800f01d03806c0d0190260480800f),(recBits% 11 0x7c1f82f014628bd15a2943a86d0ba1341e83505558aad5428e51aa3144a8750a78cf11e02d65a8b496829a530a594728c5145c0b716a2d0570ac15629c530a50f81ec3d0790f019c328640bc1742e05b0b21582a84007e0f01a8340660c41782e0440840f81d03406409811),(recBits% 11 0xf83f05e028c516a2943a86d0aa1342283d05556aa55428d518a2d4528850ea19429e43c6784f016c2d65a4b414d296528a494828a2e05b0b51682b8560ab1542a4540a714c2943e07b0f41e4340660ca1782e85c0b61642c0560800f81e83c06c0d41a0330640c41802f05c0881001e0360680c8130240440800f),(recBits% 11 0x3e13c1781f014628b515a2943a8650ba1541e83505558aad54aa851aa3145a8a512a2143a8650a788f016b2d25a0a694c296520a394628a2dc5b0b415c2b4550a915029c5287b0f21a0338660ca1782e85c0b61642c0570ac1001e83c06c0d4198320620c0168220420800f81e03a0700d81a0260440800f)]
theorem table20_0 : correct roots z20.1 d20_0 k20_0 = true := by decide +kernel
theorem single20_0 : fast roots z20.1 z20.2 d20_0 k20_0 1 = true := by decide +kernel
def q20_0 := quick z20.1 z20.2 d20_0 k20_0 2
theorem step20_0_0 : (pairRows.take 40).all q20_0 = true := by decide +kernel
theorem step20_0_1 : ((pairRows.drop 40).take 40).all q20_0 = true := by decide +kernel
theorem step20_0_2 : (((pairRows.drop 40).drop 40).take 40).all q20_0 = true := by decide +kernel
theorem step20_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q20_0 = true := by decide +kernel
theorem double20_0 : fast roots z20.1 z20.2 d20_0 k20_0 2 = true := by
  change pairRows.all q20_0 = true
  apply joinRows 40 step20_0_0
  apply joinRows 40 step20_0_1
  apply joinRows 40 step20_0_2
  exact step20_0_3
theorem checked20_0 : check roots z20.1 z20.2 d20_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table20_0 single20_0 double20_0
theorem pass20 : certify roots z20.1 z20.2 d20_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked20_0,Bool.and_self]
  · decide +kernel
theorem ready20 : ready (base roots) (OddTwo.Small.colour z20.1) z20.2 := word lab tri pass20
def z21 : ℕ × Shade := ((recBits% 11 0x3807004a282302203405624c4160a234148250320540860c911212404248410412424448086108184300520a21282484808e0c0150280360540a00e), 3)
def d21_0 : Data := ⟨![[(1, 2), (3, 6), (8, 8), (6, 4), (4, 1)], [(7, 1), (0, 2), (8, 5), (6, 6), (4, 4)], [(7, 0), (2, 4), (3, 2), (5, 6), (4, 5)], [(6, 2), (7, 4), (5, 1), (8, 7), (2, 0)]], ![[[258], [72, 258]], [[65], [257]], [[20], [9, 20], [20, 136]], [[36], [260]]]⟩
def k21_0 : Cache := ![(recBits% 11 0x7c2783f03e028c517a2b43685d09a11415562ab550a3946a8c512a2143a8650a790f09e02d85a8b414e29852ca394628a2e05b8b616a2d0570ad1582ac548a814e2985287b0f41e0338660c81742e05b0b01582a83f07c0f01b0350680c41802f05a0881081f03a0700d81a03204c08810),(recBits% 11 0x7c2783f034628bd14a1d43685d09a0aab155aaa552a394628b512a21439e43c4784f016c2d45a4b414e29852ca514928e2e05b8b616a2d0570ad1582ac550a91502943d87a0f21e0330650c81742e05b0b41602b8550800fc1f03d06c0d4198320620c01782d0440841001f03c0740e01b0320480880f),(recBits% 11 0x3e13c1f82f034628bd14a1d4368650ba1542683d06a0aab155aa951ca3145a89510a1d431e43c4784f016c2d65a4b414e29a530a594a292520a394628a2e05b0b415c2b0558a714c2943d8790f01983205d0b816c2d0580ae1582a84007e0f01a8330640c41802e0440841001e03a0700d8190260480880f),(recBits% 11 0x3e13c1780a2d4568750ba1542683d06a0aab155aaa550a3946a8c514a2543a853c878cf096c2d45a4a714d29852ca494828c2d45a0ad1562a8548a814c2943e07b0f41e43c0670cc1943205e0b816c2d0590b015c2b05507e0f41e03606a0d0198320600bc1702d0420800f81e03806c0d0190260480880f)]
theorem table21_0 : correct roots z21.1 d21_0 k21_0 = true := by decide +kernel
theorem single21_0 : fast roots z21.1 z21.2 d21_0 k21_0 1 = true := by decide +kernel
def q21_0 := quick z21.1 z21.2 d21_0 k21_0 2
theorem step21_0_0 : (pairRows.take 40).all q21_0 = true := by decide +kernel
theorem step21_0_1 : ((pairRows.drop 40).take 40).all q21_0 = true := by decide +kernel
theorem step21_0_2 : (((pairRows.drop 40).drop 40).take 40).all q21_0 = true := by decide +kernel
theorem step21_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q21_0 = true := by decide +kernel
theorem double21_0 : fast roots z21.1 z21.2 d21_0 k21_0 2 = true := by
  change pairRows.all q21_0 = true
  apply joinRows 40 step21_0_0
  apply joinRows 40 step21_0_1
  apply joinRows 40 step21_0_2
  exact step21_0_3
theorem checked21_0 : check roots z21.1 z21.2 d21_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table21_0 single21_0 double21_0
theorem pass21 : certify roots z21.1 z21.2 d21_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked21_0,Bool.and_self]
  · decide +kernel
theorem ready21 : ready (base roots) (OddTwo.Small.colour z21.1) z21.2 := word lab tri pass21
def z22 : ℕ × Shade := ((recBits% 11 0xe02c0128608c1081701a02c04626b0960ac044082904982300488909202104184808a10e18830852092120220320600941201902c0540700c), 1)
def d22_0 : Data := ⟨![[(7, 3), (1, 7), (4, 8), (5, 6), (6, 2)], [(3, 8), (4, 2), (8, 4), (6, 6), (5, 0)], [(8, 6), (3, 4), (7, 2), (2, 0), (6, 3)], [(5, 3), (0, 2), (2, 7), (7, 4), (4, 5)]], ![[[18], [130], [18, 96]], [[24], [24, 34]], [[260]], [[20], [9, 20], [20, 33]]]⟩
def k22_0 : Cache := ![(recBits% 11 0xf84f07e0bc0d18a2f45a8ad0ea1b42a84d08a0f415562ab554aa54728c512a2143a863c4784f016b2d45a0a694c294520a394628a2e05b0b51682b8560aa1522985287c0f21e0340670ca1902f05d0b21602b0550800fc1f03d0780d81a8340640c41802f05c0841001e03a06c0d0190260480880f),(recBits% 11 0x3e13c1f81f014628bd15a2943a86d0ba1342283505558aad552a951ca3145a8a510a1d432853c4784f016c2d45a4a714c296528a494628a2dc5b0b51682b4558aa15029c5307c0f41a0338640bc1742e05a0b21602b8550800fc1f03d06a0d0198310600bc170220420800f01d0360680c8130240440800f),(recBits% 11 0x1f09e0fc0d16a2b43a86d0ca1742684507a0cab155aa851ca3545a8950ca14f19e23c2780b596a2d0534a614b294520a39451702d85a8b415c2b4560aa1522a0538a614a1f03d87a0d01983205d0b816c2d0590b015c2b0550800f81e0360680c81802f05a0880f81e03a06c0d0130240440800f),(recBits% 11 0xf82f03e028c517a2b43a86d0ca1742a84d08a0aab1552a9550a394628b514a2543a853c6788f096c2d65a4b414e29a530a594a29251ca28b816e2d4570ac1562a4540a70f61e83c8780ca1902e85c0b61602b85507e0f41e03606a0d0198320620c0178220420780e81c0320480880f)]
theorem table22_0 : correct roots z22.1 d22_0 k22_0 = true := by decide +kernel
theorem single22_0 : fast roots z22.1 z22.2 d22_0 k22_0 1 = true := by decide +kernel
def q22_0 := quick z22.1 z22.2 d22_0 k22_0 2
theorem step22_0_0 : (pairRows.take 40).all q22_0 = true := by decide +kernel
theorem step22_0_1 : ((pairRows.drop 40).take 40).all q22_0 = true := by decide +kernel
theorem step22_0_2 : (((pairRows.drop 40).drop 40).take 40).all q22_0 = true := by decide +kernel
theorem step22_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q22_0 = true := by decide +kernel
theorem double22_0 : fast roots z22.1 z22.2 d22_0 k22_0 2 = true := by
  change pairRows.all q22_0 = true
  apply joinRows 40 step22_0_0
  apply joinRows 40 step22_0_1
  apply joinRows 40 step22_0_2
  exact step22_0_3
theorem checked22_0 : check roots z22.1 z22.2 d22_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table22_0 single22_0 double22_0
theorem pass22 : certify roots z22.1 z22.2 d22_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked22_0,Bool.and_self]
  · decide +kernel
theorem ready22 : ready (base roots) (OddTwo.Small.colour z22.1) z22.2 := word lab tri pass22
def z23 : ℕ × Shade := ((recBits% 11 0x1c07506a04a29432820940a81301a022c258288910209410810c012221641882892120224428840c01442504808e0cc1281802c0540a00e), 1)
def d23_0 : Data := ⟨![[(7, 4), (4, 0), (2, 6), (6, 5), (1, 7)], [(8, 0), (6, 2), (5, 8), (2, 3), (7, 7)], [(5, 0), (6, 7), (7, 2), (3, 6), (4, 4)], [(8, 2), (3, 3), (4, 7), (0, 0), (5, 4)]], ![[[18], [18, 260]], [[384], [20, 384]], [[72], [34, 72]], [[9], [33], [20, 33]]]⟩
def k23_0 : Cache := ![(recBits% 11 0x3e13c1f82f034628bd15a1b42e85509a0f41a82aac554aa546a8c516a254428750c790f11e13c05b0b516929852ca514928c5145c0b51682b4560ab1542a4540a714c2943e07b0f41e0340670c81702d0590b015c2a84007e0f41e0350680c81883005e0b81682103e0780e01a03204808810),(recBits% 11 0x3e0fc0d18a2d4568750da1942e84d08a0f41955aaa552aa14628b514a2143a8650a790f19e02d85acb516829c534a514929051ca28b816a2d0570ad1542a4530a50f81ec3d0790f01a0330640bc1742e05b0b41642c0560aa1001e83c06c0d41a0330620c01782d0440800f81e0360680c8130240440800f),(recBits% 11 0x1f09e0fc0f80a2f45a8ad14a1d43285d0aa1342283d06a0aab154aa851ca3545a8a512a21432853c878cf116a2d0538a694c294524a39451702dc5b0b515c2b4558a915029c5307a0f21e0338650c81742e05b0b41602b8560aa1001f03d0780d81a0330620b8168220420800f81e03a0700d8190240440800f),(recBits% 11 0x1f09e0fc1781a2f45a8ad0ea1b43285d09a0f419562ab554aa14728d518a2944a8750ca14f19e23c2780b596a2d0538a694c296528a494728c5145b8b616a2d0568ac15629c5287c0f61e0340670ca1782e85b0b41642b0550800fc1f03c06c0d01903105e0881082003e0780e81a0320440800f)]
theorem table23_0 : correct roots z23.1 d23_0 k23_0 = true := by decide +kernel
theorem single23_0 : fast roots z23.1 z23.2 d23_0 k23_0 1 = true := by decide +kernel
def q23_0 := quick z23.1 z23.2 d23_0 k23_0 2
theorem step23_0_0 : (pairRows.take 40).all q23_0 = true := by decide +kernel
theorem step23_0_1 : ((pairRows.drop 40).take 40).all q23_0 = true := by decide +kernel
theorem step23_0_2 : (((pairRows.drop 40).drop 40).take 40).all q23_0 = true := by decide +kernel
theorem step23_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q23_0 = true := by decide +kernel
theorem double23_0 : fast roots z23.1 z23.2 d23_0 k23_0 2 = true := by
  change pairRows.all q23_0 = true
  apply joinRows 40 step23_0_0
  apply joinRows 40 step23_0_1
  apply joinRows 40 step23_0_2
  exact step23_0_3
theorem checked23_0 : check roots z23.1 z23.2 d23_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table23_0 single23_0 double23_0
theorem pass23 : certify roots z23.1 z23.2 d23_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked23_0,Bool.and_self]
  · decide +kernel
theorem ready23 : ready (base roots) (OddTwo.Small.colour z23.1) z23.2 := word lab tri pass23
def batch : Palette := [z20, z21, z22, z23]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready20
  · exact ready21
  · exact ready22
  · exact ready23
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B20

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B24
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z24 : ℕ × Shade := ((recBits% 11 0x701600a8328e0941181302202312582b0110a0b40c81502182302480851092104148208810c210310600a0128248320620c0130250340600b80e), 1)
def d24_0 : Data := ⟨![[(5, 2), (8, 7), (7, 0), (6, 5), (4, 4)], [(3, 3), (5, 7), (6, 8), (8, 4), (1, 2)], [(6, 0), (3, 4), (4, 8), (2, 2), (7, 6)], [(0, 2), (8, 0), (2, 3), (4, 7), (5, 4)]], ![[[384]], [[66], [258], [96, 258]], [[136], [17, 136]], [[17], [36], [36, 129]]]⟩
def k24_0 : Cache := ![(recBits% 11 0x1f09e028c517a2d4528750da1942a84d08a0f415562ab552a3946a8b514a25442853c8788f096c2d45a4b414e298528a494728c5145c0b716a2b8568ac1562a4538a60f41e43c0670cc1943205d0b816c2d0580ac1542003f07c0f01b0350660c81883005e0b81682204007c0f01d03806c0d0190240440800f),(recBits% 11 0xf84f05e07c0518a2d4568a50ca1742683d06a0aaad552a951aa2d45289510a1d429e43c6780b616b2d2534a51492905185c0b716c2d0568ac1542a4540a714a1f03d87a0f21a0338660ca1902e85c0b61682c8580ae1582a84007e0f81a8340660c41802f05c0841001f03c0740e01a0320440800f),(recBits% 11 0xf83f05e07c0516a2b4528750da1942e85509a1141e83505554aa146a8b514a2143a8650a78cf11e12d85acb514e29a530a594929051ca30b816c2d4570ad1582ac550a915029c530a50f81ec3c0680ca1902e85b0b41642c0560800f81e03606a0d01802f05a0881001f03c0740d0190260480880f),(recBits% 11 0x1f09e0fc1780a3145e8a50ea1b42a84d08a0eab155aaa552a3946a8c516a2944a8750c78cf11e13c05b0b596a2d25a0a714c296528a494828c2dc5a0ad1582ac550a814e2983e07a0f21e0340650c81782e05b0b41642b84007a0f01b0350680c81883005e0b81102103e0780e81c03404808810)]
theorem table24_0 : correct roots z24.1 d24_0 k24_0 = true := by decide +kernel
theorem single24_0 : fast roots z24.1 z24.2 d24_0 k24_0 1 = true := by decide +kernel
def q24_0 := quick z24.1 z24.2 d24_0 k24_0 2
theorem step24_0_0 : (pairRows.take 40).all q24_0 = true := by decide +kernel
theorem step24_0_1 : ((pairRows.drop 40).take 40).all q24_0 = true := by decide +kernel
theorem step24_0_2 : (((pairRows.drop 40).drop 40).take 40).all q24_0 = true := by decide +kernel
theorem step24_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q24_0 = true := by decide +kernel
theorem double24_0 : fast roots z24.1 z24.2 d24_0 k24_0 2 = true := by
  change pairRows.all q24_0 = true
  apply joinRows 40 step24_0_0
  apply joinRows 40 step24_0_1
  apply joinRows 40 step24_0_2
  exact step24_0_3
theorem checked24_0 : check roots z24.1 z24.2 d24_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table24_0 single24_0 double24_0
theorem pass24 : certify roots z24.1 z24.2 d24_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked24_0,Bool.and_self]
  · decide +kernel
theorem ready24 : ready (base roots) (OddTwo.Small.colour z24.1) z24.2 := word lab tri pass24
def z25 : ℕ × Shade := ((recBits% 11 0xe01a85506a041282102a02c04622c416122244288105a06408608c012221041449091114224440840c214c2504808c1141802a05209c0c816), 4)
def d25_0 : Data := ⟨![[(7, 6), (8, 8), (2, 7), (5, 3), (4, 1)], [(3, 5), (6, 0), (4, 3), (8, 6), (7, 1)], [(4, 0), (5, 8), (0, 7), (3, 3), (6, 6)], [(8, 1), (2, 0), (6, 8), (5, 2), (1, 3)]], ![[[20], [36]], [], [[9], [17]], [[6], [66], [36, 66]]]⟩
def k25_0 : Cache := ![(recBits% 11 0x7c2783f054628bd14a1d4368650aa1341e82aac556aa54728d518a254428750c790f11e13c05b0b596a2d25a0a694c296528a494828e518a28b816a2b8558aa14e2985287b0f41e43c0670c81742e05b0b41602b85607e0f41e03606a0d0198310600bc1682204207c0f01d0380680c8130240440800f),(recBits% 11 0x7c1781f014628b515a1d43285d0aa1341a82aab554aa546a8c516a294428750c790f19e22d85acb514d298528a494828e5145c0b616a2d0570ad1582ac550a814e2985287c0f61e4340670ca1902f05d0b61642b05507e0f81e8360680cc1883005e0b81102104007c0f01d03806c0d0190260480880f),(recBits% 11 0x1f09e0fc1781f014628bd16a2b4528750da1942e85509a0d415562a9550a3946a8c514a254428650a78cf11e02d45a4b414d29852ca514828c5145b8b61682b8568aa1522a05287c0f41e4340670cc1782e85c0b61602b04007c0f41e0340660c81882d0440841001f03c0740e01a03204c09010),(recBits% 11 0x7c2782f034628bd16a1b43285d08a0f419562ab554aa55428d516a2944a8850ea19429e43c2780b616b2d25a0a694b292518a28b816c2d0560ab1542a4538a60f81e83c8780d019c3205d0b816c2d0590b015c2b0550800fc1f0350680cc190310600b81682003c0740e01b0320480880f)]
theorem table25_0 : correct roots z25.1 d25_0 k25_0 = true := by decide +kernel
theorem single25_0 : fast roots z25.1 z25.2 d25_0 k25_0 1 = true := by decide +kernel
def q25_0 := quick z25.1 z25.2 d25_0 k25_0 2
theorem step25_0_0 : (pairRows.take 40).all q25_0 = true := by decide +kernel
theorem step25_0_1 : ((pairRows.drop 40).take 40).all q25_0 = true := by decide +kernel
theorem step25_0_2 : (((pairRows.drop 40).drop 40).take 40).all q25_0 = true := by decide +kernel
theorem step25_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q25_0 = true := by decide +kernel
theorem double25_0 : fast roots z25.1 z25.2 d25_0 k25_0 2 = true := by
  change pairRows.all q25_0 = true
  apply joinRows 40 step25_0_0
  apply joinRows 40 step25_0_1
  apply joinRows 40 step25_0_2
  exact step25_0_3
theorem checked25_0 : check roots z25.1 z25.2 d25_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table25_0 single25_0 double25_0
theorem pass25 : certify roots z25.1 z25.2 d25_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked25_0,Bool.and_self]
  · decide +kernel
theorem ready25 : ready (base roots) (OddTwo.Small.colour z25.1) z25.2 := word lab tri pass25
def z26 : ℕ × Shade := ((recBits% 11 0x701601a832865041381502604404624c458822141481902182244480841071242444508810c214420600a41402504908c0c81582604a0540680c), 4)
def d26_0 : Data := ⟨![[(4, 8), (7, 3), (5, 1), (8, 5), (6, 0)], [(6, 3), (1, 2), (8, 0), (5, 8), (7, 1)], [(3, 0), (2, 3), (5, 2), (6, 6), (4, 7)], [(7, 8), (0, 0), (4, 3), (2, 1), (3, 7)]], ![[], [[66], [66, 260]], [[36], [24, 36]], [[24], [24, 65], [24, 129]]]⟩
def k26_0 : Cache := ![(recBits% 11 0x1f09e0bc0518a2d4568750ca1742a84d06a0aab155aaa550a3946a8c514a2543a853c6784f016a2d25a0a694b294520a39461702dc5a8b415c2ac550a91502985287c0f61e4340660ca1782e85c0b61642c0570ac1001f83e07a0f01b0350680cc1883005e0b81682104007c0f01d03806c0d0190260480880f),(recBits% 11 0x7c1f81f014628ad14a1d43685508a0d41555aaa550a354628a510a1d432853c8788f096c2d65a8b494d298524a39461702d85a8b415c2b0550a914e2985287b0f41e43c0680ce198328640bc1742e05a0b21602b8560aa1001f83e07a0f01b0340640c41802f05c0b41102103c0740e01b03204c09011),(recBits% 11 0x7c2782f03e028c517a2d45286d0ca1742a84d08a0f41a82aac556aa54728d518a2d45289510a1d432853c8784f016c2d45a4a714c296528a494728c5145c0b415c2b4558aa1502985287b0f41e4338660c81702d85a0b015c2b0550800fc1f03606a0d01983105e0b8110210400740e0190260480880f),(recBits% 11 0x7c2783f05e068c516a2b4368650ba1542683d05556aa954a8e51aa3145a89510a1cf21e33c4784f016b2d45a4b414e29852ca514929051c5c0b616a2d0570ad1582ac550a814e2943c8780d01943205e0ba16c2d0590b01541f03d0780d41a0330600bc168220400780e81b03204c0900f)]
theorem table26_0 : correct roots z26.1 d26_0 k26_0 = true := by decide +kernel
theorem single26_0 : fast roots z26.1 z26.2 d26_0 k26_0 1 = true := by decide +kernel
def q26_0 := quick z26.1 z26.2 d26_0 k26_0 2
theorem step26_0_0 : (pairRows.take 40).all q26_0 = true := by decide +kernel
theorem step26_0_1 : ((pairRows.drop 40).take 40).all q26_0 = true := by decide +kernel
theorem step26_0_2 : (((pairRows.drop 40).drop 40).take 40).all q26_0 = true := by decide +kernel
theorem step26_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q26_0 = true := by decide +kernel
theorem double26_0 : fast roots z26.1 z26.2 d26_0 k26_0 2 = true := by
  change pairRows.all q26_0 = true
  apply joinRows 40 step26_0_0
  apply joinRows 40 step26_0_1
  apply joinRows 40 step26_0_2
  exact step26_0_3
theorem checked26_0 : check roots z26.1 z26.2 d26_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table26_0 single26_0 double26_0
theorem pass26 : certify roots z26.1 z26.2 d26_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked26_0,Bool.and_self]
  · decide +kernel
theorem ready26 : ready (base roots) (OddTwo.Small.colour z26.1) z26.2 := word lab tri pass26
def z27 : ℕ × Shade := ((recBits% 11 0x701601a8728a0941182102a04405582b0110a0840e6009112021241482091116218420600a41402504908c114220320620a8148280320600a00e), 1)
def d27_0 : Data := ⟨![[(5, 7), (0, 6), (7, 4), (8, 3), (4, 0)], [(2, 4), (6, 7), (4, 2), (3, 3), (8, 0)], [(1, 0), (2, 8), (5, 6), (7, 7), (6, 4)], [(7, 5), (4, 4), (5, 0), (6, 6), (3, 8)]], ![[[17], [384], [17, 384]], [[260], [136, 260]], [[34]], [[72]]]⟩
def k27_0 : Cache := ![(recBits% 11 0x7c2780a3145a8ad0ea1942e85509a0f415562ab552aa14728d516a2944a8850a790f19e23c25b0b596a2d25a0a714d29852ca514928e5145c0b716c2d4570ad1582ac548a814e1ec3d0790f019c330650c81742e05a0b015c2003f07c0f01b0350680cc1802f05a0881001f03c0740e01b03204c0900f),(recBits% 11 0xf83f05e07c0517a2d4368650ba1542283505558aa55428e51aa3145a8a512a2143a8650a790f19e23c05b0b516829c534a514928e5145c0b716a2b8568ac1562a8548a814e2985287c0f21e0340670ca1782e85b0b41642c0550800f81e8360680c81782e05a0881001f03a0700d81a02604808810),(recBits% 11 0x1f09e07c0518a2d4528750da1942e84d08a0f41a82aac554aa55428e518a2d44a8750a78cf09e02d65a8b496829a530a594828e518a28b816e2d0570ad1522a0530a50f81ec3d0790f01a0338660c81782e85b0b215c2b0550800fc1e0360680cc1883005e0b8110210400740e01b03204808810),(recBits% 11 0x3e13c1781a3145e8b515a2943a86d0ca1742684507a0d41555aaa552a3946a8c516a2143a863c8784f016a2d2538a614b294524a394628a2e05b8b51682b4558aa1522a05307b0f41e0340670cc1782e05a0b21602b85507c0f41e0350680cc1903005c0b41102104007c0f01d03806c0d0190260480880f)]
theorem table27_0 : correct roots z27.1 d27_0 k27_0 = true := by decide +kernel
theorem single27_0 : fast roots z27.1 z27.2 d27_0 k27_0 1 = true := by decide +kernel
def q27_0 := quick z27.1 z27.2 d27_0 k27_0 2
theorem step27_0_0 : (pairRows.take 40).all q27_0 = true := by decide +kernel
theorem step27_0_1 : ((pairRows.drop 40).take 40).all q27_0 = true := by decide +kernel
theorem step27_0_2 : (((pairRows.drop 40).drop 40).take 40).all q27_0 = true := by decide +kernel
theorem step27_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q27_0 = true := by decide +kernel
theorem double27_0 : fast roots z27.1 z27.2 d27_0 k27_0 2 = true := by
  change pairRows.all q27_0 = true
  apply joinRows 40 step27_0_0
  apply joinRows 40 step27_0_1
  apply joinRows 40 step27_0_2
  exact step27_0_3
theorem checked27_0 : check roots z27.1 z27.2 d27_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table27_0 single27_0 double27_0
theorem pass27 : certify roots z27.1 z27.2 d27_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked27_0,Bool.and_self]
  · decide +kernel
theorem ready27 : ready (base roots) (OddTwo.Small.colour z27.1) z27.2 := word lab tri pass27
def batch : Palette := [z24, z25, z26, z27]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready24
  · exact ready25
  · exact ready26
  · exact ready27
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B24

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B28
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z28 : ℕ × Shade := ((recBits% 11 0x1c0750250ca082504203405624b0504a08408608c092224248085893110218420620c01282484608a1101903105209c0d0190300540a00e), 0)
def d28_0 : Data := ⟨![[(1, 5), (5, 7), (8, 2), (4, 4), (7, 6)], [(5, 4), (6, 3), (7, 5), (8, 7), (0, 2)], [(4, 8), (6, 2), (2, 1), (7, 7), (3, 4)], [(2, 2), (4, 3), (3, 1), (8, 4), (6, 5)]], ![[[18]], [[33], [33, 72]], [[72], [36, 72]], [[24], [260]]]⟩
def k28_0 : Cache := ![(recBits% 11 0x1f07e07c0518a2f4568750da1742283505556aa954aa851aa3145a8850ea19429e33c4780b616b2d45a0a714d29852ca494828e518a28b816e2d85a0ae15a2b0548a814e1f03d0790d0198328640b816c2c8570aa0fc1f03d0780d81a8330620c01782e05a0881082003a0700d81a03204c08810),(recBits% 11 0x7c2781f014628ad14a1d43285d0aa0f41a82aac556aa55428e51aa294428650a790f19e22d85a8b414e29a530a514828e5145c0b716c2d4570ad1582ac540a60f81ec3c8780d019c330650c81782e85c0b61682b8560aa1001f83e07a0f01a8340660c81802f05c0b41102003e0780e01b03204808810),(recBits% 11 0xf84f05e068c517a2b4528750da1942e85509a1141e83505554aa55428e518a2d4528950ca14f21e33c4780b516829c534a614929051ca28b816e2d4570ad1562a8548a814e2985287b0f41e4340670ca1782e85c0b61642b85607e0f41e0350680c81802f05c0880f81e03a0700d0190240440800f),(recBits% 11 0x3e13c1781f0145a8ad0ea1942e85509a0f41a82aac556aa55428e51aa3145289510a19429e33c4784f016b2d25a0a694c296528a414728c5145c0b716c2d4570ad1562a8540a714c2943d8780d019c3305e0ba1702d0590b015c2a84007e0f41b0350660c41802e05a0881082003e0740e01b0260440800f)]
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
def z29 : ℕ × Shade := ((recBits% 11 0x380b00d409470460540981101a022c258088904a05408604c0122242428841051242204308510818428850094118228320620c0148280340640a00f), 2)
def d29_0 : Data := ⟨![[(1, 0), (3, 1), (2, 8), (6, 4), (8, 3)], [(6, 7), (4, 0), (7, 8), (5, 6), (3, 5)], [(4, 7), (7, 1), (8, 0), (6, 8), (0, 4)], [(8, 4), (4, 8), (2, 5), (7, 7), (5, 0)]], ![[[10], [10, 36]], [[72]], [], [[36]]]⟩
def k29_0 : Cache := ![(recBits% 11 0xf83f05e07c0517a2b45286d0ca1742283d06a0aab1552a851ca354628b510a1d432853c4784f016c2d45a0a714c296524a394628a2e05a8b415c2b4560a915029c530a50f81ec3d0780ce1943205e0b816c2c8580ae1582a84007e0f01a8340620c01782204207c0e81c03204c09010),(recBits% 11 0x3e13c0f80a3145e8b515a2943a86d0ca1742283d06a0aaad54aa851ca3545a8a512a21432853c8788f096a2d2534a614b292520a39461702d85a8b415c2b0558aa15229c5307b0f41e0340670cc1902f05d0b81682c8570aa0fc1f03d06a0d0198320600bc1682204007c0f01d03806c0d0190260480800f),(recBits% 11 0x7c2783f014628bd15a2943a86d0ba1141a82aab554aa14728d518a294428750a790f11e13c05b0b51692d0538a614b29451ca314516e2d85a8b415c2b4560aa15029c5307c0f61e83c8680ce1983285d0b816c2c0570ac1001f83e07a0d81a8340660c81802e05a0881082003e0780e01b0320440800f),(recBits% 11 0x1f09e0bc0d18a2f4568750ca1742684506558aa954a8e518a2d4528950ea19429e33c4784f016c2d65a8b496829c534a594a292520a394628a2dc5a8ad1582ac550a714c2943e07b0f41e0340670c81782e85c0b21602b8550800f41e03606a0d0198320600bc1702d0440840f81e03a0700d0190260480880f)]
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
def z30 : ℕ × Shade := ((recBits% 11 0x701600a8128a50ca082504604c0880cc456120a412821039813004889010a20c4148209212022c428610c0128248460880cc1482604a0600a814), 3)
def d30_0 : Data := ⟨![[(5, 6), (3, 1), (4, 7), (8, 0), (2, 4)], [(4, 2), (6, 6), (5, 0), (8, 8), (0, 1)], [(4, 8), (8, 2), (7, 1), (1, 5), (6, 0)], [(2, 7), (7, 6), (6, 8), (5, 1), (3, 4)]], ![[[20], [260], [9, 20]], [[33], [33, 260]], [[384], [20, 384]], [[12]]]⟩
def k30_0 : Cache := ![(recBits% 11 0xf84f05e07c0516a2b43a8650ba1541e83505558aa95428e51aa2d45289510a1d432853c878cf11e12d85acb516829a530a594a292520a314516e2d85a8ae15a2b0558a915029c5307c0f61e0328640bc1742d8590b01582a83f07c0f01b0350680c81883005e0841001e03806c0d0190260440800f),(recBits% 11 0x1f09e0bc0f80a3145a8a50ea1942e85507a0d415562ab552aa14728d518a2d4528750ca14f21e33c05b0b596a2d0538a694c294520a39451702dc5a8b415c2ac550a814c1f03d87a0f21a0338650bc1742e0580ae1582003e07a0f01b0350680cc1802f05a0841001f03c0700d81a0320480800f),(recBits% 11 0x3e13c0518a2f45a8a50ea1942a84d08a0f41555aa9550a3945a8a512a21431e33c4784f016a2d25a0a614b294520a394628a2e05b0b51682b8560ab1522a0538a50f81ec3d0790ce1983285e0b816c2c8570ac1001f83e07a0d81a0320620c01782e05a0880f81e03a0700d81a0320440800f),(recBits% 11 0xf84f07e0bc0518a2f45a8750da1942e85508a0f41a82aab554aa14728d518a25442853c8784f016b2d25a0a694b294524a41461702d85a8ae1562a8548a714c2943d87a0f21e0340670cc1942f05d0b81682c8580ae1582a83f07a0d41a0330640c01782d0440800f81d03806c0d0130240440800f)]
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
def z31 : ℕ × Shade := ((recBits% 11 0x380700542a8350251c12821029882c241681902a04304600911051222404488610a1883084a090114220310520a0130240340640b80c), 0)
def d31_0 : Data := ⟨![[(5, 7), (4, 2), (3, 1), (7, 5), (8, 6)], [(8, 1), (6, 8), (0, 4), (2, 7), (7, 6)], [(2, 4), (4, 1), (1, 7), (8, 2), (6, 6)], [(7, 2), (6, 3), (4, 8), (5, 1), (3, 7)]], ![[[24], [24, 96], [24, 129]], [[5], [129], [5, 384]], [[6], [258], [24, 258]], []]⟩
def k31_0 : Cache := ![(recBits% 11 0x7c1781f0145a8ad14a1b43285d0aa1141e83505558aa55428e518a2d4528950ea18f21e23c25b0b59692d0538a694c296528a494828e5145c0b716c2d4570ad1582a0538a60f61e0340670cc1902f05c0b41642c0570aa1001f83c06c0d4198320620b81682104007c0f01d03806c0d0190260480800f),(recBits% 11 0xf83f05e068c516a2b43a86d0ba13422832ab554aa55428d518a29432853c878cf11e02d85acb414e29a530a51492905145c0b616a2d0570ad1582ac550a814c2943d87a0f21e0340660ca1902f05d0b816c2d0590b01582a84007c0f41e03606a0d0198320620c01702d04007c0f01d03204c09010),(recBits% 11 0x1f09e0bc0f80a3145a8ad0ea1742683d06a0aab155aaa552aa14728d516a2944a8850ca14f19e23c2780b596a2d2534a594a28e518a28b816e2d85a8ae1562a8540a714c2943d87a0f01a0338660bc1742d0590b015c2a84007c0f41b0350660c81883005e0b81682103e0740e01b03404c0900f),(recBits% 11 0x3e13c1f82a3145e8b515a2943a86d0ca1742a84d08a0f41a82aab554aa54728d516a2143a863c8788f016b2d45a0a714d298528a494828e2e05b0b415c2b0558a914e2985287b0f21e0340670ca1902f05d0b61682c8580aa0fc1f03d06a0d01903005e0b8168220420800f81e03a0700d0190260440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B28
