module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B128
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

def z128 : ℕ × Shade := ((recBits% 11 0x1c8548a9048382102a04c0880d015c13817008851020840a4488890920a410608a21422644c0840c014c2504908c114220310560580a00e), 1)
def d128_0 : Data := ⟨![[(5, 5), (6, 4), (7, 6), (1, 0), (0, 8)], [(2, 7), (8, 0), (3, 4), (4, 5), (7, 8)], [(8, 2), (1, 5), (5, 0), (2, 4), (4, 3)], [(3, 7), (8, 3), (6, 8), (7, 5), (5, 4)]], ![[[3], [3, 40]], [[20], [132], [9, 20]], [[48], [3, 48], [5, 48]], [[136], [288], [136, 288]]]⟩
def k128_0 : Cache := ![(recBits% 11 0x6d1da2b434628bd16a2b4528750ca1742a84506a0aab155aa9550a614aa9451ca2d4528850ca14ca192320560ab95429c530a514828e5147a0f31e43c4660cb1922a0538a60f81ec3d0790f019c330650c81782d85a0b015c2b0550800fc1f03d0780d01983205e0b81681c0360680880f),(recBits% 11 0x1b4768ad0518a2f45a8750da1942684507a0aaad54aa852ea5946a8c516a294428750ca14ca192320560ab9562aa538a694c296528a494828e518a28f41e43c4780cc196324640a915029c530a50f81e43c0660ca1782e05b0b41642b8560800fc1e8350660c81883005a0740d81a0260480800f),(recBits% 11 0x3692d1da1a3145a8ad0ea1b43284d08a0f41955aaa552aa14c295528a3946a8c514a254428750c64cc89902b0558aa95429c534a614828e518a28f31e2330658c91902a4540a614a1ec3d0790f0198328640ba1702d0580ae1582a84007c0f41b0350680c81883005c0b40e81b03204c0880f),(recBits% 11 0xda3b414628bd16a2943a86d0ca1342283d05558aa94c29652aa514728c516a2944a8750ca14ca193322640ac1572aa550a714d296528a494828a3cc790f11e032c650c915029c530a50f81ec3d0790d019c328640bc1742e05b0b41642c0570ac1001f83e07a0d81a8330620c01782e03a06c0d0190240440800f)]
theorem table128_0 : correct roots z128.1 d128_0 k128_0 = true := by decide +kernel
theorem single128_0 : fast roots z128.1 z128.2 d128_0 k128_0 1 = true := by decide +kernel
def q128_0 := quick z128.1 z128.2 d128_0 k128_0 2
theorem step128_0_0 : (pairRows.take 40).all q128_0 = true := by decide +kernel
theorem step128_0_1 : ((pairRows.drop 40).take 40).all q128_0 = true := by decide +kernel
theorem step128_0_2 : (((pairRows.drop 40).drop 40).take 40).all q128_0 = true := by decide +kernel
theorem step128_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q128_0 = true := by decide +kernel
theorem double128_0 : fast roots z128.1 z128.2 d128_0 k128_0 2 = true := by
  change pairRows.all q128_0 = true
  apply joinRows 40 step128_0_0
  apply joinRows 40 step128_0_1
  apply joinRows 40 step128_0_2
  exact step128_0_3
theorem checked128_0 : check roots z128.1 z128.2 d128_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table128_0 single128_0 double128_0
theorem pass128 : certify roots z128.1 z128.2 d128_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked128_0,Bool.and_self]
  · decide +kernel
theorem ready128 : ready (base roots) (OddTwo.Small.colour z128.1) z128.2 := word lab tri pass128
def z129 : ℕ × Shade := ((recBits% 11 0x1a4548641c108150160238044488510212422825039412244448810b20c30850899130218420630a414025049090118228320540a00a80c), 2)
def d129_0 : Data := ⟨![[(5, 0), (4, 3), (3, 1), (8, 5), (7, 4)], [(1, 6), (6, 5), (2, 0), (5, 7), (3, 3)], [(7, 3), (2, 8), (6, 0), (4, 1), (8, 7)], [(0, 7), (5, 6), (6, 3), (1, 0), (7, 5)]], ![[[48], [10, 48], [48, 260]], [[10], [68], [10, 68]], [[68], [260]], [[33], [33, 66]]]⟩
def k129_0 : Cache := ![(recBits% 11 0xda4b456868c515a2943285d0aa1341e82aab552aa14ba9652aa5146a8c516a294428750ca14ca193324640ac1572ac554aa14e29a530a594a29051ca31451e63c8660cb1922a4538a60f81ec3c0680cc1902f05d0b81682c8580ae1541f83d0780d8198320620c01701d03806c0d0190260480800f),(recBits% 11 0x1b4968ad0da0a3145e8ad14a1d4368650ba1141e83505554aa55429852ea554728d518a2d44a8850ea1942994326648c81582a8538a694c292520a39451e83c8788f0194324640a914e2943d87a0f21e0340670c81782e05b0b21602b85607e0f41e0350680c01702d03a0700d01902604808810),(recBits% 11 0xda3b456828b514a1b43285d0aa1141e832ab554aa54c29752ca3946a8c516a2544287328644c81572a8538a694a292520a31451e83c8788f019832c650c91902a4540a714c2943e07a0f01a0330640b816c2d0590ae1582a84007e0f81e03606a0d0198320620c01702d03a0700d8190260440800f),(recBits% 11 0x1b4968ed15a0a3145e8b515a2943a8650ba1542684506556aa954a9752ca514628b514a2143a8632864cc89902b055caa94e296528a494828c3d0798f21e0330658ca1902a05387c0f61e83c8780ce198328640bc1702d8590b015c2003f07c0f41e0340660c81882f05c0740e01b03404c08810)]
theorem table129_0 : correct roots z129.1 d129_0 k129_0 = true := by decide +kernel
theorem single129_0 : fast roots z129.1 z129.2 d129_0 k129_0 1 = true := by decide +kernel
def q129_0 := quick z129.1 z129.2 d129_0 k129_0 2
theorem step129_0_0 : (pairRows.take 40).all q129_0 = true := by decide +kernel
theorem step129_0_1 : ((pairRows.drop 40).take 40).all q129_0 = true := by decide +kernel
theorem step129_0_2 : (((pairRows.drop 40).drop 40).take 40).all q129_0 = true := by decide +kernel
theorem step129_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q129_0 = true := by decide +kernel
theorem double129_0 : fast roots z129.1 z129.2 d129_0 k129_0 2 = true := by
  change pairRows.all q129_0 = true
  apply joinRows 40 step129_0_0
  apply joinRows 40 step129_0_1
  apply joinRows 40 step129_0_2
  exact step129_0_3
theorem checked129_0 : check roots z129.1 z129.2 d129_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table129_0 single129_0 double129_0
theorem pass129 : certify roots z129.1 z129.2 d129_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked129_0,Bool.and_self]
  · decide +kernel
theorem ready129 : ready (base roots) (OddTwo.Small.colour z129.1) z129.2 := word lab tri pass129
def z130 : ℕ × Shade := ((recBits% 11 0x390b204829032020940a813015c138144288105209410818a11412804448810820c410600a2136214420620c21442484808e0c8180290480580a814), 3)
def d130_0 : Data := ⟨![[(4, 0), (1, 4), (7, 8), (8, 1), (5, 5)], [(6, 2), (7, 1), (5, 0), (4, 4), (8, 8)], [(0, 6), (3, 8), (5, 2), (6, 4), (2, 1)], [(3, 7), (2, 6), (6, 8), (7, 2), (1, 5)]], ![[[48], [48, 129], [48, 130]], [[48], [48, 257]], [[9], [40], [5, 40]], [[10], [12], [130]]]⟩
def k130_0 : Cache := ![(recBits% 11 0xda2b436828c516a2943a8650aa1341e83505558aad54aa8530a5d4aa8e51aa2944a8850a650c9992322560ab9562aa550a714c294520a394628a3c8788cb194320540a714c2943e07b0f41e4340670cc1942f05d0b81642c05607e0f81e83c06c0d41a0320620bc1702d03a0700d81a03204c09011),(recBits% 11 0x6d1da1b4145a8ad14a1b43285d0aa1141e832ac556aa95429852ea514728d518a2944a8750a650c91912b055cab15529c534a614929051ca30f41e0330648c81522a0530a50f81e83c8780d01983285e0b816c2d0570ac1542003f07c0f41e03606a0d0198310600bc1681d03806c0d0190260480800f),(recBits% 11 0x1b4968ed0da0a2d4568a50ea1b43285d09a11419562ab554aa14ba9652aa514728d518a2d4528950ea18ca192322640ab1552a8530a594a29251ca30f31e23c0660c81522a05307c0f61e8338650c81782e85c0b61682c8580ae0fc1f03c06c0d41903005e0700d81a02604808810),(recBits% 11 0x6d25a3b456868c517a2d45286d0ca1542683d06a0aab1552a9530a594a28c516a2543a8650a650c99912b055caa14d296528a414628a3d0798f21e23c0660cb194324548a814e2985287c0f61e8340660c81742e05b0b41642c0560aa0fc1f0340660c41802f05c0740e01b0240440800f)]
theorem table130_0 : correct roots z130.1 d130_0 k130_0 = true := by decide +kernel
theorem single130_0 : fast roots z130.1 z130.2 d130_0 k130_0 1 = true := by decide +kernel
def q130_0 := quick z130.1 z130.2 d130_0 k130_0 2
theorem step130_0_0 : (pairRows.take 40).all q130_0 = true := by decide +kernel
theorem step130_0_1 : ((pairRows.drop 40).take 40).all q130_0 = true := by decide +kernel
theorem step130_0_2 : (((pairRows.drop 40).drop 40).take 40).all q130_0 = true := by decide +kernel
theorem step130_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q130_0 = true := by decide +kernel
theorem double130_0 : fast roots z130.1 z130.2 d130_0 k130_0 2 = true := by
  change pairRows.all q130_0 = true
  apply joinRows 40 step130_0_0
  apply joinRows 40 step130_0_1
  apply joinRows 40 step130_0_2
  exact step130_0_3
theorem checked130_0 : check roots z130.1 z130.2 d130_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table130_0 single130_0 double130_0
theorem pass130 : certify roots z130.1 z130.2 d130_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked130_0,Bool.and_self]
  · decide +kernel
theorem ready130 : ready (base roots) (OddTwo.Small.colour z130.1) z130.2 := word lab tri pass130
def z131 : ℕ × Shade := ((recBits% 11 0x1c8590691c8182502203405808e09c02104128210314022244085109210304600a2108188300520a2140258450640c41482504805c0700d), 1)
def d131_0 : Data := ⟨![[(8, 5), (6, 6), (7, 7), (4, 4), (2, 2)], [(8, 3), (0, 5), (7, 8), (5, 6), (3, 7)], [(1, 4), (8, 0), (2, 5), (5, 8), (6, 2)], [(6, 4), (7, 2), (5, 7), (4, 0), (1, 5)]], ![[[20], [260], [66, 260]], [[9], [257]], [[260], [288]], [[66], [17, 66], [66, 136]]]⟩
def k131_0 : Cache := ![(recBits% 11 0x1b4768ad0d16a2b43a86d0ca1742684506558aad54aa852ea554a28e51aa2d4528950ca14ca19232055cab15429c534a514929051ca28f41e43c4780cc194324640a915029c530a50f81e83c8650c81782e05b0b415c2b05507e0f81e0350680cc190310600bc1702d03806c0d0190260480880f),(recBits% 11 0x6d25a2b434628bd16a2b43a86d0ca1742283aab552aa14c29752aa514728d516a254428532864cc9191320560ab9562aa534a614b294524a414728a3d0790f1194324640a914e2943d87a0f019c330650c81782e85b0b41642c0570aa0f81e83c06a0d0198320600bc0e81c03204c0880f),(recBits% 11 0xda2b414628bd0ea1b43284d08a0f415562ab554aa14c29752aa514728d518a2d44a8850ea18c9992322640ab9552a8534a614b29051ca28f41e43c4780cc194324548a714c2943e07b0f21e0340670ca1902f05c0b61602b8560aa1001f83d0780d41a0330620c01782e05a0740d01902604808810),(recBits% 11 0x1b4968ed0518a2f45a8ad0da1942e85509a1141a82aac554aa14c29752ca5146a8c514a2544287328648c89582ae558aa94d296524a39461e83c4780cc196324548a814c2943d0790f01a0328640b816c2d0590ae1542003f07c0f41e0350680c81883005e0b81681d03806c0d0190240440800f)]
theorem table131_0 : correct roots z131.1 d131_0 k131_0 = true := by decide +kernel
theorem single131_0 : fast roots z131.1 z131.2 d131_0 k131_0 1 = true := by decide +kernel
def q131_0 := quick z131.1 z131.2 d131_0 k131_0 2
theorem step131_0_0 : (pairRows.take 40).all q131_0 = true := by decide +kernel
theorem step131_0_1 : ((pairRows.drop 40).take 40).all q131_0 = true := by decide +kernel
theorem step131_0_2 : (((pairRows.drop 40).drop 40).take 40).all q131_0 = true := by decide +kernel
theorem step131_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q131_0 = true := by decide +kernel
theorem double131_0 : fast roots z131.1 z131.2 d131_0 k131_0 2 = true := by
  change pairRows.all q131_0 = true
  apply joinRows 40 step131_0_0
  apply joinRows 40 step131_0_1
  apply joinRows 40 step131_0_2
  exact step131_0_3
theorem checked131_0 : check roots z131.1 z131.2 d131_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table131_0 single131_0 double131_0
theorem pass131 : certify roots z131.1 z131.2 d131_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked131_0,Bool.and_self]
  · decide +kernel
theorem ready131 : ready (base roots) (OddTwo.Small.colour z131.1) z131.2 := word lab tri pass131
def batch : Palette := [z128, z129, z130, z131]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready128
  · exact ready129
  · exact ready130
  · exact ready131
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B128

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B132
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

def z132 : ℕ × Shade := ((recBits% 11 0x1c834869048082502a0440680b011c1a2244084908a10408508851092104145109a132218420620c218029050096118228330500540a00e), 0)
def d132_0 : Data := ⟨![[(1, 2), (0, 8), (7, 4), (6, 6), (5, 3)], [(5, 2), (3, 6), (6, 5), (2, 1), (7, 3)], [(7, 6), (8, 8), (4, 1), (3, 2), (1, 3)], [(2, 2), (6, 1), (5, 7), (8, 6), (4, 3)]], ![[[3], [65], [40, 65]], [[136], [136, 288]], [[10], [18], [18, 136]], [[288], [5, 288], [20, 288]]]⟩
def k132_0 : Cache := ![(recBits% 11 0xda3b45686d0518a2f4568a50ea1b43285d09a1141e82aac556aa55429852ea554a28e51aa2d44a8850a650c89902b0558aa95429c530a594928e3cc790f11e032c648c815029c5287c0f61e83c8780d019c330650c81782e85c0b215c2a84007e0f81e03606a0d0198310600bc1681c03606409812),(recBits% 11 0x6d25a2b434628b515a2943a86d0ba1542684507a0d41555aa852ca554a28d518a2d4528750ca14ca193322640ac1552a8538a694b294524a41461e83cc790f119832c650a91502983e07b0f41e0340650c81782e85c0b61682c8580ae1542003e0780d81a0320620c01782d0360680c8130240440800f),(recBits% 11 0x6d25a3b414628bd16a294368650aa1342283d05558aa954a9852ea594aa8d518a2d44a8850c650c9991320560ab9562aa550a694c296528a494728c5147a0f31e23c0660ca192320548a814e2985287c0f21e0340670ca1902e85a0b21602b04007c0f0198320620bc1702d03806c0d0190240440800f),(recBits% 11 0x6d25a0a3145a8ad0ea1942e85509a0d415562ab554aa55429852ea554728d518a2d45289510a1d42993324640ac1572ac538a694a292520a38f31e23c0660cb192320548a814c2943d8790f019c330650ba1702d85a0ae1582a84007e0f81e83606a0d0190310600bc1702d03806c0d0130240440800f)]
theorem table132_0 : correct roots z132.1 d132_0 k132_0 = true := by decide +kernel
theorem single132_0 : fast roots z132.1 z132.2 d132_0 k132_0 1 = true := by decide +kernel
def q132_0 := quick z132.1 z132.2 d132_0 k132_0 2
theorem step132_0_0 : (pairRows.take 40).all q132_0 = true := by decide +kernel
theorem step132_0_1 : ((pairRows.drop 40).take 40).all q132_0 = true := by decide +kernel
theorem step132_0_2 : (((pairRows.drop 40).drop 40).take 40).all q132_0 = true := by decide +kernel
theorem step132_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q132_0 = true := by decide +kernel
theorem double132_0 : fast roots z132.1 z132.2 d132_0 k132_0 2 = true := by
  change pairRows.all q132_0 = true
  apply joinRows 40 step132_0_0
  apply joinRows 40 step132_0_1
  apply joinRows 40 step132_0_2
  exact step132_0_3
theorem checked132_0 : check roots z132.1 z132.2 d132_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table132_0 single132_0 double132_0
theorem pass132 : certify roots z132.1 z132.2 d132_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked132_0,Bool.and_self]
  · decide +kernel
theorem ready132 : ready (base roots) (OddTwo.Small.colour z132.1) z132.2 := word lab tri pass132
def z133 : ℕ × Shade := ((recBits% 11 0x721641a45486904829010460840970684908209410810a1140222414820a2130214300520a2140250470640c4158260480580700d), 0)
def d133_0 : Data := ⟨![[(5, 3), (4, 2), (8, 4), (6, 6), (7, 7)], [(5, 7), (7, 4), (4, 3), (8, 8), (3, 2)], [(1, 7), (6, 1), (3, 3), (7, 2), (5, 6)], [(0, 7), (2, 8), (1, 5), (8, 1), (6, 4)]], ![[], [[40], [17, 40], [40, 260]], [[130]], [[5], [5, 258], [5, 288]]]⟩
def k133_0 : Cache := ![(recBits% 11 0x6d25a3b434628bd15a1d43685509a1141a82aab554aa55429752ca554a28d518a2d4428750ca14ca192320560ab15429c530a594a29251ca30f41e63c8660cb1922a4540a70f81ec3d0780ce1983205e0ba1682c8580ae1542003e07a0f01b0350680cc190310600bc1702d03a0700d0190260440800f),(recBits% 11 0x1b4968ad0d18a2b4528650ba1542683d06a0aaad552a8530a5d4b29451ca3545289510a1d42994326644c81572ac554aa14e29a530a594a292520a31451e83cc788cb1942a0538a60f61e43c0680ce1942f05d0b41642b05507e0f81e83c0680cc1903005e0b81681d03806c0c8130240440800f),(recBits% 11 0xda3b45686d0518a2f4568a50ea1942e84d08a0f41a82aac552aa14c29652aa514728b512a1d42994326648c81582ac550a714d298524a41451e63c8788f0196324640a714c2943e07b0f01a0338660ca1782e85c0b61642c0570ac1541f83d0780d81a8330620c01702d03a0700d81a03204808810),(recBits% 11 0x1b49686d0518a2d4528750ba1542683d06558aad552a9550a614ba9451ca3545a8a512a1d43193322640ab9562a8534a594a29051ca30f41e63c8788f0196328648c81522a0538a60f81e83c8780d019c3305d0b61682c8580ae1001f83e0780d81a8320620c01701c03604c09010)]
theorem table133_0 : correct roots z133.1 d133_0 k133_0 = true := by decide +kernel
theorem single133_0 : fast roots z133.1 z133.2 d133_0 k133_0 1 = true := by decide +kernel
def q133_0 := quick z133.1 z133.2 d133_0 k133_0 2
theorem step133_0_0 : (pairRows.take 40).all q133_0 = true := by decide +kernel
theorem step133_0_1 : ((pairRows.drop 40).take 40).all q133_0 = true := by decide +kernel
theorem step133_0_2 : (((pairRows.drop 40).drop 40).take 40).all q133_0 = true := by decide +kernel
theorem step133_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q133_0 = true := by decide +kernel
theorem double133_0 : fast roots z133.1 z133.2 d133_0 k133_0 2 = true := by
  change pairRows.all q133_0 = true
  apply joinRows 40 step133_0_0
  apply joinRows 40 step133_0_1
  apply joinRows 40 step133_0_2
  exact step133_0_3
theorem checked133_0 : check roots z133.1 z133.2 d133_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table133_0 single133_0 double133_0
theorem pass133 : certify roots z133.1 z133.2 d133_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked133_0,Bool.and_self]
  · decide +kernel
theorem ready133 : ready (base roots) (OddTwo.Small.colour z133.1) z133.2 := word lab tri pass133
def z134 : ℕ × Shade := ((recBits% 11 0x1a4548640c8082502202b82702e011122042082502a042824448810a210418610a0136218420610c01482804a0921202203105409c0700d), 1)
def d134_0 : Data := ⟨![[(2, 6), (4, 8), (8, 7), (5, 2), (6, 0)], [(1, 3), (7, 8), (5, 0), (3, 7), (4, 6)], [(7, 4), (8, 8), (3, 0), (5, 6), (2, 7)], [(7, 6), (8, 5), (6, 8), (0, 7), (1, 0)]], ![[[80], [80, 260]], [[18], [24]], [[260]], [[3], [66], [66, 129]]]⟩
def k134_0 : Cache := ![(recBits% 11 0x1b49686d0518a2f4568750da1742a84d06a0aab155aaa552aa14c29752ca554728c516a2944a8850ea194299232055cab15529a530a594a29051ca31451e83c8780cc194324640a914e2985287c0f61e83c0680ce1982f05d0b41642c0570aa1001f03d06c0d41a0330640c41802f05a0700d81a02604808810),(recBits% 11 0x6d25a3b434628bd16a2b4528750da1942e84d08a0f41a82aac554aa14c29752ca514728d518a2544287326648c89902b055cab15529c534a614b292520a394628a3cc788f0198324640a91502985287a0f219c330650c81702d8580ae1582a84007c0f41e0360680cc1882f05a0740e01a03204808810),(recBits% 11 0x1b4968ad0517a2d43a86d0ca1542684507a0aab155aa952ea594aa8e51aa3145a89510a1d43194326648c89902ae558aa95429c534a614b294524a414728c3d0790f1198324640a914e2985287c0f61e43c0670cc1943205d0b816c2d0590b015c2b05507e0f41e03606a0cc1883005a0700d0190260440800f),(recBits% 11 0x6d25a3b456828c517a2d45286d0ca1542683d05558aad5529852ea594aa8d518a2d44a8750c650c9991320560ab9552a8534a514928c5147a0f31e43c4780cc196328648c815229c5287c0f61e83c8780d019c330640b816c2d0590ae1582a84007e0f81e83c06a0d0198320620b81681b03406408810)]
theorem table134_0 : correct roots z134.1 d134_0 k134_0 = true := by decide +kernel
theorem single134_0 : fast roots z134.1 z134.2 d134_0 k134_0 1 = true := by decide +kernel
def q134_0 := quick z134.1 z134.2 d134_0 k134_0 2
theorem step134_0_0 : (pairRows.take 40).all q134_0 = true := by decide +kernel
theorem step134_0_1 : ((pairRows.drop 40).take 40).all q134_0 = true := by decide +kernel
theorem step134_0_2 : (((pairRows.drop 40).drop 40).take 40).all q134_0 = true := by decide +kernel
theorem step134_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q134_0 = true := by decide +kernel
theorem double134_0 : fast roots z134.1 z134.2 d134_0 k134_0 2 = true := by
  change pairRows.all q134_0 = true
  apply joinRows 40 step134_0_0
  apply joinRows 40 step134_0_1
  apply joinRows 40 step134_0_2
  exact step134_0_3
theorem checked134_0 : check roots z134.1 z134.2 d134_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table134_0 single134_0 double134_0
theorem pass134 : certify roots z134.1 z134.2 d134_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked134_0,Bool.and_self]
  · decide +kernel
theorem ready134 : ready (base roots) (OddTwo.Small.colour z134.1) z134.2 := word lab tri pass134
def z135 : ℕ × Shade := ((recBits% 11 0x390720522a4348241c0a80d015112124228410520840e5088990820a3045009a132218318520a0128248480880c41482804c0900a814), 4)
def d135_0 : Data := ⟨![[(3, 0), (1, 2), (6, 3), (7, 6), (5, 5)], [(8, 2), (7, 1), (1, 8), (4, 0), (3, 6)], [(4, 6), (8, 1), (5, 7), (7, 2), (6, 5)], [(8, 5), (5, 3), (6, 6), (0, 7), (2, 1)]], ![[[10], [130]], [[24]], [[48], [48, 66]], [[5], [257], [40, 257]]]⟩
def k135_0 : Cache := ![(recBits% 11 0xda3b45686d0518a2f45a8ad0ea1b43285509a0f41a82aac554aa54c29652aa514628a512a1d4328532864cc89902b055caa95429c534a5149290514798f21e032c650c915029c530a50f81ec3d0790ce198328640bc1742e05a0b21602b8560aa1001f83e06c0d41802f05c0740e01a03204c09011),(recBits% 11 0xda4b476868c516a2b43a86d0ba1141e832ab554aa14c29752ca514728d514a2544285328648c89902b055caa95429c534a514929051ca30f41e43c4658ca1902a4540a714c2943c8780d0198328640bc16c2d0590ae1541f83e07a0d4198320600bc1702d03a0700d81a03204c0800f),(recBits% 11 0x6d25a3b414628bd16a2943a86d0ca1542684507558aa954aa8530a554a28c516a2944a8750ca14c999232255cab1552a8534a614a28e518a28f41e2330658c81522a0530a50f81ec3d0790ce1983285e0ba16c2c8580ae1001f03d0780d81a8340660c81802f05c0b40e81c0360680c8130240440800f),(recBits% 11 0x3692d1da2a2f45a8ad0ea1b43285d09a0cab155aaa552aa14b295528a3946a8c516a2543a8650a650c999132055caa95429a52ca514928c5147a0f31e43c0658ca1902a4538a50f81ec3d0790f019c330650bc1702d85a0ae1582a83f07c0f41e03606a0d01903105e0b80d8190260440800f)]
theorem table135_0 : correct roots z135.1 d135_0 k135_0 = true := by decide +kernel
theorem single135_0 : fast roots z135.1 z135.2 d135_0 k135_0 1 = true := by decide +kernel
def q135_0 := quick z135.1 z135.2 d135_0 k135_0 2
theorem step135_0_0 : (pairRows.take 40).all q135_0 = true := by decide +kernel
theorem step135_0_1 : ((pairRows.drop 40).take 40).all q135_0 = true := by decide +kernel
theorem step135_0_2 : (((pairRows.drop 40).drop 40).take 40).all q135_0 = true := by decide +kernel
theorem step135_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q135_0 = true := by decide +kernel
theorem double135_0 : fast roots z135.1 z135.2 d135_0 k135_0 2 = true := by
  change pairRows.all q135_0 = true
  apply joinRows 40 step135_0_0
  apply joinRows 40 step135_0_1
  apply joinRows 40 step135_0_2
  exact step135_0_3
theorem checked135_0 : check roots z135.1 z135.2 d135_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table135_0 single135_0 double135_0
theorem pass135 : certify roots z135.1 z135.2 d135_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked135_0,Bool.and_self]
  · decide +kernel
theorem ready135 : ready (base roots) (OddTwo.Small.colour z135.1) z135.2 := word lab tri pass135
def batch : Palette := [z132, z133, z134, z135]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready132
  · exact ready133
  · exact ready134
  · exact ready135
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B132

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B136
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

def z136 : ℕ × Shade := ((recBits% 11 0x390b20d21a4120e0840a8130220340470088910213414815021412244408590620a308608c01322183184a0901101902804a0580a814), 1)
def d136_0 : Data := ⟨![[(8, 0), (3, 6), (4, 3), (0, 8), (6, 4)], [(6, 7), (5, 6), (7, 0), (2, 3), (8, 4)], [(8, 2), (1, 6), (4, 4), (5, 3), (6, 0)], [(5, 5), (3, 7), (7, 2), (2, 6), (1, 3)]], ![[[24], [65], [20, 65]], [], [[80]], [[136]]]⟩
def k136_0 : Cache := ![(recBits% 11 0x1b4968ad0d18a2f45a8ad0ea1b43285d09a0f419562ab554aa14c29652aa5146a8c516a2944a8650a64cc89902ae558aa95429852ca514728a3d0798f11e0330658ca14e2985287c0f01a0338650bc1742d85a0b21582a83f07c0f01b0350680c81882f05a0740d81a03204c08810),(recBits% 11 0x368ed15a0a2d4568a50da1942e84507a0d415562ab552aa14c295528a3545a8a512a1942994326648c89582ac554a714d29852ca494828e3d0798f219832c640a814e2943e07b0f41e43c0680ca1902f05d0b816c2d0590b015c2b05507c0f41e03606a0d0198320620c01782e05a0740d81a0260480800f),(recBits% 11 0x6d25a2b434628bd16a2b43a86d0ca1342283d06558aad552a9550a614ba9652aa514728d514a2543a8650a64cc89572ac554aa14d298528a414728a3d0788f0194324640a914c2943e07b0f21e0338650c81782e85a0b21602b0550800fc1e83c06c0d41a0320620c01782e03a0700d81a0320480880f),(recBits% 11 0x3692d1da2b434628b515a294368650aa1342283d06558aad4c295528a3545a8a510a1942994326644c81582ac554a694c296528a494728c5147a0f31e4330658ca1522a0538a60f81ec3d0780d0198328640ba1702d8590b015c2b0550800f81e0350680c81883005a0740d8190240440800f)]
theorem table136_0 : correct roots z136.1 d136_0 k136_0 = true := by decide +kernel
theorem single136_0 : fast roots z136.1 z136.2 d136_0 k136_0 1 = true := by decide +kernel
def q136_0 := quick z136.1 z136.2 d136_0 k136_0 2
theorem step136_0_0 : (pairRows.take 40).all q136_0 = true := by decide +kernel
theorem step136_0_1 : ((pairRows.drop 40).take 40).all q136_0 = true := by decide +kernel
theorem step136_0_2 : (((pairRows.drop 40).drop 40).take 40).all q136_0 = true := by decide +kernel
theorem step136_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q136_0 = true := by decide +kernel
theorem double136_0 : fast roots z136.1 z136.2 d136_0 k136_0 2 = true := by
  change pairRows.all q136_0 = true
  apply joinRows 40 step136_0_0
  apply joinRows 40 step136_0_1
  apply joinRows 40 step136_0_2
  exact step136_0_3
theorem checked136_0 : check roots z136.1 z136.2 d136_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table136_0 single136_0 double136_0
theorem pass136 : certify roots z136.1 z136.2 d136_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked136_0,Bool.and_self]
  · decide +kernel
theorem ready136 : ready (base roots) (OddTwo.Small.colour z136.1) z136.2 := word lab tri pass136
def z137 : ℕ × Shade := ((recBits% 11 0x1c8348a40413815025c0b8042482d03204280448881051843045189a132260430620c0128238300520a0130250480580a80c), 4)
def d137_0 : Data := ⟨![[(5, 5), (4, 7), (2, 3), (7, 6), (1, 2)], [(5, 0), (3, 2), (7, 7), (8, 3), (6, 8)], [(3, 6), (4, 3), (2, 2), (7, 1), (6, 7)], [(0, 3), (6, 6), (1, 5), (5, 2), (8, 7)]], ![[[48], [10, 48]], [[40], [136], [136, 260]], [[12], [80], [5, 80]], [[65], [258], [65, 258]]]⟩
def k137_0 : Cache := ![(recBits% 11 0xda4b4768ad0d18a2f4568a50ca1742a84d08a0f41a82aac554aa55429852aa514628b514a2543a8632864cc91902b055caa94d29852ca514828e518a28f41e4330658ca1922a4540a714c1f03d87a0d019c3205d0b81682c8580ae1542003f07a0f01a8330640c41802f05a0740d0190240440800f),(recBits% 11 0x3692d15a1a2d4568a50ea1942e85509a0f419562ab530a5d4aa9451aa2d45289510a1942993324644c81572ac554aa14d29852ca414728a3d0798f21e232c650a915029c5307c0f61e83c0680ce1983285e0ba1702d85a0b015c2b0550800fc1f03c06c0d0190310600b40e81c0360680c8130240440800f),(recBits% 11 0x1b4968ad0da0a3145e8ad14a1d4368650ba1342283d06a0aab1552a9530a554a28e518a2d4528950ea194299232055caa95429a530a594a290518a28f41e63c8660cb194324548a814e2985287c0f61e8340670c81782e85c0b41642c0570aa1001e83606a0d01802f05c0740e01a0260440800f),(recBits% 11 0xda2b436828bd16a2b45286d0aa1141e832ac556aa954aa8530a5d4b295528a3946a8b514a254428632864cc91902b055caa14e29a528a49471e83c8780cc194324640a914e2983e07b0f21e0340670cc1943205e0ba16c2d0590b015c2b04007e0f81e83c06c0d41983005e0b80e81c03604c09010)]
theorem table137_0 : correct roots z137.1 d137_0 k137_0 = true := by decide +kernel
theorem single137_0 : fast roots z137.1 z137.2 d137_0 k137_0 1 = true := by decide +kernel
def q137_0 := quick z137.1 z137.2 d137_0 k137_0 2
theorem step137_0_0 : (pairRows.take 40).all q137_0 = true := by decide +kernel
theorem step137_0_1 : ((pairRows.drop 40).take 40).all q137_0 = true := by decide +kernel
theorem step137_0_2 : (((pairRows.drop 40).drop 40).take 40).all q137_0 = true := by decide +kernel
theorem step137_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q137_0 = true := by decide +kernel
theorem double137_0 : fast roots z137.1 z137.2 d137_0 k137_0 2 = true := by
  change pairRows.all q137_0 = true
  apply joinRows 40 step137_0_0
  apply joinRows 40 step137_0_1
  apply joinRows 40 step137_0_2
  exact step137_0_3
theorem checked137_0 : check roots z137.1 z137.2 d137_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table137_0 single137_0 double137_0
theorem pass137 : certify roots z137.1 z137.2 d137_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked137_0,Bool.and_self]
  · decide +kernel
theorem ready137 : ready (base roots) (OddTwo.Small.colour z137.1) z137.2 := word lab tri pass137
def z138 : ℕ × Shade := ((recBits% 11 0x7215209052064040b80b011c138044684502141224428849081422684c8870c418429849090118220310600a81402602c0540a00d), 0)
def d138_0 : Data := ⟨![[(5, 1), (7, 3), (6, 6), (8, 2), (1, 4)], [(4, 1), (5, 3), (7, 7), (0, 6), (6, 8)], [(7, 6), (8, 5), (4, 7), (6, 3), (2, 1)], [(8, 6), (3, 7), (1, 1), (2, 5), (5, 4)]], ![[], [[33], [129]], [], [[10], [288], [10, 288]]]⟩
def k138_0 : Cache := ![(recBits% 11 0x3692d15a1a3145a8ad14a1942e85509a0f415562ab554aa14c296528a354628a512a2143994322640ab9552a8534a594a292520a31451e83cc790f1198328648a915029c5307c0f61e43c0680ce198328640ba1702d0590b015c2b0550800fc1f03c06a0d0198320600bc1702d03a0700d81a0320440800f),(recBits% 11 0x6d25a3b414628bd16a2b45286d0ca1742a84d07a0aaad54aa8530a5d4aa9451ca3545a8a512a18c999232255cab1552a8534a594a28e518a28f41e63c8660cb194320538a50f81e83c8670cc1942f05d0b81642b8560800fc1f03c06c0d41a0330640c41782e05a0740d0190260440800f),(recBits% 11 0x6d25a3b4145e8b514a1d4368650aa1341e82aac556aa954a9752ca554728d518a2d4428750c650c89902ac554aa14e296528a494728c5147a0f31e23c0660cb194324640a915029c530a50f81ec3c8670ca1902f05b0b41642c05507c0f41e03606a0d0190310600bc1702d0380680c8130240440800f),(recBits% 11 0xda3b454628b515a1d43685d09a1141e832ac556aa95429852ca554a28e51aa2d45289510a1942994326648c89902ac554aa14e29a528a494828e518a28f31e43c4780cb194320540a714c2943e07b0f41a0330650c81782e85b0b41642b8560aa1001f03c06c0c81802f05a0740d8190260480800f)]
theorem table138_0 : correct roots z138.1 d138_0 k138_0 = true := by decide +kernel
theorem single138_0 : fast roots z138.1 z138.2 d138_0 k138_0 1 = true := by decide +kernel
def q138_0 := quick z138.1 z138.2 d138_0 k138_0 2
theorem step138_0_0 : (pairRows.take 40).all q138_0 = true := by decide +kernel
theorem step138_0_1 : ((pairRows.drop 40).take 40).all q138_0 = true := by decide +kernel
theorem step138_0_2 : (((pairRows.drop 40).drop 40).take 40).all q138_0 = true := by decide +kernel
theorem step138_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q138_0 = true := by decide +kernel
theorem double138_0 : fast roots z138.1 z138.2 d138_0 k138_0 2 = true := by
  change pairRows.all q138_0 = true
  apply joinRows 40 step138_0_0
  apply joinRows 40 step138_0_1
  apply joinRows 40 step138_0_2
  exact step138_0_3
theorem checked138_0 : check roots z138.1 z138.2 d138_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table138_0 single138_0 double138_0
theorem pass138 : certify roots z138.1 z138.2 d138_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked138_0,Bool.and_self]
  · decide +kernel
theorem ready138 : ready (base roots) (OddTwo.Small.colour z138.1) z138.2 := word lab tri pass138
def z139 : ℕ × Shade := ((recBits% 11 0x390e915209010460540680b011c1222442849082042804448810a2124145089a132260430850c218029051092118220330500580680c), 1)
def d139_0 : Data := ⟨![[(2, 0), (3, 7), (8, 3), (5, 8), (1, 5)], [(4, 7), (3, 4), (6, 8), (7, 3), (5, 5)], [(7, 2), (1, 8), (5, 3), (6, 7), (8, 0)], [(8, 6), (6, 0), (7, 7), (4, 4), (0, 8)]], ![[[12], [3, 12], [12, 258]], [[24]], [[130], [68, 130]], [[257], [48, 257]]]⟩
def k139_0 : Cache := ![(recBits% 11 0x1b49686d0518a2f45686d0ba1542684505558aad552a852ea594aa8d518a2d44a8850ea1942994326648c89902b055caa94d29852ca514929051ca31451e83c8788cc194320548a714c2943e07b0f01a0338660ca1742e05b0b41602b8560aa1001f0350680c81883005e0740e01b0340480800f),(recBits% 11 0x368ed15a1b414628bd16a2b4528750da1942a84d08a0f419562aa550a594aa9451ca3145a8a512a1d4328532864cc89582aa550a714d296528a494828c514798f21e232c650c815029c530a50f81e8340670cc1942f05d0b816c2c0570ac1001f83c06c0d41a0320620c01782d03a0700d8190260440800f),(recBits% 11 0x6d1da1b4145e8b515a1b43285507a0d415562ab554aa54c29752ca5546a8c512a2143a86328648c89902b0554aa14e298528a494728c3cc788f019832c648a91502985287c0f61e43c0680ce198328640bc1742e0590b015c2b0550800fc1f03c06c0d41a0320600bc1702d03a0700d81a03204c0900f),(recBits% 11 0x3692d1da2b434628bd16a2b43a8650ba11419562ab552a614ba95528a3946a8a510a1942994324640ac1572ac550a714d298520a39451e83c8780cc196328648c815029c5307c0f41e43c0680cc1942f05c0b61682b8560aa0fc1f03d0780d81a8340660c81802f05a06c0d0190240440800f)]
theorem table139_0 : correct roots z139.1 d139_0 k139_0 = true := by decide +kernel
theorem single139_0 : fast roots z139.1 z139.2 d139_0 k139_0 1 = true := by decide +kernel
def q139_0 := quick z139.1 z139.2 d139_0 k139_0 2
theorem step139_0_0 : (pairRows.take 40).all q139_0 = true := by decide +kernel
theorem step139_0_1 : ((pairRows.drop 40).take 40).all q139_0 = true := by decide +kernel
theorem step139_0_2 : (((pairRows.drop 40).drop 40).take 40).all q139_0 = true := by decide +kernel
theorem step139_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q139_0 = true := by decide +kernel
theorem double139_0 : fast roots z139.1 z139.2 d139_0 k139_0 2 = true := by
  change pairRows.all q139_0 = true
  apply joinRows 40 step139_0_0
  apply joinRows 40 step139_0_1
  apply joinRows 40 step139_0_2
  exact step139_0_3
theorem checked139_0 : check roots z139.1 z139.2 d139_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table139_0 single139_0 double139_0
theorem pass139 : certify roots z139.1 z139.2 d139_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked139_0,Bool.and_self]
  · decide +kernel
theorem ready139 : ready (base roots) (OddTwo.Small.colour z139.1) z139.2 := word lab tri pass139
def batch : Palette := [z136, z137, z138, z139]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready136
  · exact ready137
  · exact ready138
  · exact ready139
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B136

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B140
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

def z140 : ℕ × Shade := ((recBits% 11 0x348240c8082302a03b814448490820a412821021422804288490620a410610c11802885009b10c18830852092120228320620c01282402c0540700c), 4)
def d140_0 : Data := ⟨![[(5, 0), (2, 3), (7, 6), (3, 8), (1, 1)], [(4, 1), (8, 6), (3, 2), (6, 8), (7, 3)], [(8, 5), (4, 8), (2, 1), (0, 0), (5, 6)], [(7, 8), (5, 1), (8, 7), (1, 2), (6, 3)]], ![[[10], [5, 10], [10, 132]], [[24]], [[5], [257], [5, 80]], [[130], [288], [130, 288]]]⟩
def k140_0 : Cache := ![(recBits% 11 0x1b4968ed1518a2f45a8a50da1942e85509a0f41a82aac552aa14c297528a3545a8a510a1942994326648c89902b055cab14d296528a494828e518a28f41e63c8788cc194324548a814e2983e0790f01a0338660c81742e05a0b21602b8560aa1001f03c0680cc1882f05a0740e0190240440800f),(recBits% 11 0x6d1da2b414628bd14a1d4368650aa1341e82aab552aa14ba9652aa5146a8c516a294428750c650c91912b0558aa95429c530a514928e518a28f41e63c8788cc196324640a915029c530a50f81ec340670cc1942e85c0b61642c0560800fc1e83c06c0d4198320600b81681d03806c0c8130240440800f),(recBits% 11 0xda3b456868c517a2b43a86d0ca1742683aac556aa954aa8530a5d4aa8e51aa3145a8a512a1942994326648ac1552a8534a614b294524a394628a3cc790f0196328648a714c2943d87a0f01a0338640bc1742e05a0b215c2a84007e0f41e0360680cc1903105e0b81681a03204c08810),(recBits% 11 0x368ed0518a2b4528750ba1542684506558aad552a9530a5d4b29551ca2d44a8850e64cc919132055cab1552a8530a594a290518a28f41e63c0660cb194320548a814e2943e07b0f41e43c0680ce198328640b816c2d0590ae1582a84007e0f41e0360680cc1903005e0b81681d03806c0d0190260440800f)]
theorem table140_0 : correct roots z140.1 d140_0 k140_0 = true := by decide +kernel
theorem single140_0 : fast roots z140.1 z140.2 d140_0 k140_0 1 = true := by decide +kernel
def q140_0 := quick z140.1 z140.2 d140_0 k140_0 2
theorem step140_0_0 : (pairRows.take 40).all q140_0 = true := by decide +kernel
theorem step140_0_1 : ((pairRows.drop 40).take 40).all q140_0 = true := by decide +kernel
theorem step140_0_2 : (((pairRows.drop 40).drop 40).take 40).all q140_0 = true := by decide +kernel
theorem step140_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q140_0 = true := by decide +kernel
theorem double140_0 : fast roots z140.1 z140.2 d140_0 k140_0 2 = true := by
  change pairRows.all q140_0 = true
  apply joinRows 40 step140_0_0
  apply joinRows 40 step140_0_1
  apply joinRows 40 step140_0_2
  exact step140_0_3
theorem checked140_0 : check roots z140.1 z140.2 d140_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table140_0 single140_0 double140_0
theorem pass140 : certify roots z140.1 z140.2 d140_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked140_0,Bool.and_self]
  · decide +kernel
theorem ready140 : ready (base roots) (OddTwo.Small.colour z140.1) z140.2 := word lab tri pass140
def z141 : ℕ × Shade := ((recBits% 11 0xe42c8348a904829032020940b80b011c0a2244288109a0a4105088891021041c600a310c14828850092120230440620a81201602a0380680c), 4)
def d141_0 : Data := ⟨![[(1, 6), (8, 1), (4, 2), (5, 5), (3, 3)], [(8, 2), (7, 1), (6, 0), (2, 5), (3, 6)], [(6, 6), (5, 3), (4, 8), (8, 0), (0, 2)], [(1, 2), (5, 6), (7, 3), (2, 1), (6, 7)]], ![[[18], [48], [18, 288]], [[12], [12, 66], [12, 129]], [[65], [257], [65, 288]], [[66], [68]]]⟩
def k141_0 : Cache := ![(recBits% 11 0x1b4968ad0518a2f45a8a50ea1b43284507a0aaad552a9550a614ba9652aa514728c516a254428750ca14ca193322640ab9562aa550a714d298524a414728c5147a0f0194324640a914e2985287b0f21e0340670ca1902e85b0b21582a83f07a0f01a8340660c01782d03a0700d81a02604808810),(recBits% 11 0x3692d1da2b434628b515a1d4368650ba1342283d06556aa95429852ca514728c514a254428532864cc89902b0554aa14e29a528a494828c5147a0f31e43c0658ca192320548a814e2985287b0f21e0340660ca1902f05d0b816c2d0590ae1582a83e07a0d41a0330640c01782d0360680c8130240440800f),(recBits% 11 0x3692d15a0a3145a8ad14a1d42e85507a0aab155aaa552aa14c29752aa514728d518a2d4528750ca14ca193322560ab95629c534a614b2905187a0f31e0330658c815029c5287c0f21e0340670ca1902f05d0b41602b05507e0f81e83c06c0d41a0330640c01782e05a0700d81a0240440800f),(recBits% 11 0x1b4768ad0518a2d4568a50ea1b43285d09a1141a82aab552aa14c295528a3946a8b512a2143285326648c89902aa550a614b29051ca31451e83c8780cc196328640a915029c5287c0f61e83c8780cc1943205e0ba16c2c8580ae1582a84007c0f41b0350680cc1882f05c0b40e81b03204808810)]
theorem table141_0 : correct roots z141.1 d141_0 k141_0 = true := by decide +kernel
theorem single141_0 : fast roots z141.1 z141.2 d141_0 k141_0 1 = true := by decide +kernel
def q141_0 := quick z141.1 z141.2 d141_0 k141_0 2
theorem step141_0_0 : (pairRows.take 40).all q141_0 = true := by decide +kernel
theorem step141_0_1 : ((pairRows.drop 40).take 40).all q141_0 = true := by decide +kernel
theorem step141_0_2 : (((pairRows.drop 40).drop 40).take 40).all q141_0 = true := by decide +kernel
theorem step141_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q141_0 = true := by decide +kernel
theorem double141_0 : fast roots z141.1 z141.2 d141_0 k141_0 2 = true := by
  change pairRows.all q141_0 = true
  apply joinRows 40 step141_0_0
  apply joinRows 40 step141_0_1
  apply joinRows 40 step141_0_2
  exact step141_0_3
theorem checked141_0 : check roots z141.1 z141.2 d141_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table141_0 single141_0 double141_0
theorem pass141 : certify roots z141.1 z141.2 d141_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked141_0,Bool.and_self]
  · decide +kernel
theorem ready141 : ready (base roots) (OddTwo.Small.colour z141.1) z141.2 := word lab tri pass141
def z142 : ℕ × Shade := ((recBits% 11 0x1a4720a4041081302203405702e01112124228410520940e508a0940224444840c01442845009a10a188308510a0124230310540a0120160280380680c), 1)
def d142_0 : Data := ⟨![[(6, 4), (7, 2), (5, 0), (2, 8), (3, 3)], [(4, 5), (2, 0), (8, 2), (1, 8), (5, 6)], [(8, 7), (4, 8), (3, 0), (6, 5), (0, 3)], [(7, 5), (5, 8), (1, 0), (8, 4), (6, 2)]], ![[[12], [136], [12, 65]], [[18], [288], [18, 68]], [[65], [80]], [[288], [18, 288], [65, 288]]]⟩
def k142_0 : Cache := ![(recBits% 11 0x3692d1da1b414628b515a294368650ba1542684507a0d41555aaa530a594a28e51aa314528950ea14ca193324644ac1562aa538a694c296524a41461e83cc788f0196324640a91502943d87a0f21e0330650c81782e85c0b41642c0570ac0f81e0350680cc1903005e0b81681d0360680c8130240440800f),(recBits% 11 0x6d1da1a3145e8a50ea1742a84506a0aab155aaa552aa14c29752ca514628b514a2543a8650a650c999232255cab15429c530a594a292520a39451e63c8788cb194324640a814c2943d87a0f21a0338660bc16c2c8580ae1582003f0780d81a0330620c01782e05a0740e01b0260440800f),(recBits% 11 0xda4b456868c517a2d45686d0ca1742283d06558aad54aa8530a5d4b29551ca354628b514a2143a85328648ac1562aa550a714c296528a31451e83cc790f019832c648a814e2985287c0f61e0338660c81782e85c0b41602b8550800fc1e83c06c0cc1903005c0b40d81a03204808810),(recBits% 11 0x1b4968a8c516a2b4528750ba1542683d06a0aab1552a9530a5d4b29551ca3545a89510a1cc9992322640ab9562aa550a694b294520a31451e83cc790f019832c650c815029c5287c0f61e83c8780d019c330650c81742d85a0b215c2b05507e0f81e83c06c0d4198310600bc1702d03a0700d81a0260480800f)]
theorem table142_0 : correct roots z142.1 d142_0 k142_0 = true := by decide +kernel
theorem single142_0 : fast roots z142.1 z142.2 d142_0 k142_0 1 = true := by decide +kernel
def q142_0 := quick z142.1 z142.2 d142_0 k142_0 2
theorem step142_0_0 : (pairRows.take 40).all q142_0 = true := by decide +kernel
theorem step142_0_1 : ((pairRows.drop 40).take 40).all q142_0 = true := by decide +kernel
theorem step142_0_2 : (((pairRows.drop 40).drop 40).take 40).all q142_0 = true := by decide +kernel
theorem step142_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q142_0 = true := by decide +kernel
theorem double142_0 : fast roots z142.1 z142.2 d142_0 k142_0 2 = true := by
  change pairRows.all q142_0 = true
  apply joinRows 40 step142_0_0
  apply joinRows 40 step142_0_1
  apply joinRows 40 step142_0_2
  exact step142_0_3
theorem checked142_0 : check roots z142.1 z142.2 d142_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table142_0 single142_0 double142_0
theorem pass142 : certify roots z142.1 z142.2 d142_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked142_0,Bool.and_self]
  · decide +kernel
theorem ready142 : ready (base roots) (OddTwo.Small.colour z142.1) z142.2 := word lab tri pass142
def z143 : ℕ × Shade := ((recBits% 11 0x721640a4548640c118210220340580888510212422829029412244448810a210410600a21422804d88610a1882504909011c180260480580680c), 1)
def d143_0 : Data := ⟨![[(5, 4), (8, 8), (0, 0), (6, 3), (3, 2)], [(5, 5), (1, 6), (2, 2), (3, 8), (6, 4)], [(7, 8), (5, 3), (1, 2), (4, 6), (8, 0)], [(7, 7), (8, 4), (4, 3), (6, 8), (2, 5)]], ![[[288], [3, 288]], [[66]], [[288], [17, 288], [132, 288]], [[68], [260], [24, 68]]]⟩
def k143_0 : Cache := ![(recBits% 11 0x6d1da2a3145a8a50ea1b43285509a11415552a9550a614ba9652aa514728d518a2d4428650a648c89902b0558aa95429c530a594a292518a28f41e63c8788cb194324548a814c1ec3d0790d019c328640bc1742e05b0b41642c05507e0f81e83c06a0cc1903005c0b40e81c03404c0800f),(recBits% 11 0x3692d1da1a3145e8ad14a1d4368650aa1342283d06a0aab1552a9550a614ba9451aa3145289510a1942993322640ab9552a8534a614828e518a28f41e63c8788cc194324548a814e1e83c8780d019c328640bc1742e05a0b215c2b0550800f41e0360680c81882f05c0700d0190260480880f),(recBits% 11 0xda3b4145e8b514a1b42e85508a0f41a82aac556aa94c29652aa3946a8b512a2143194322640ac1572ac554aa14e29a52ca514929051ca31451e83c8780cc196328640a914e2943e07a0f21e0330650c81782d85a0b215c2b04007e0f81e83c06a0cc190310600bc1702d03a0700d81a03204c0900f),(recBits% 11 0x3692d1da2b4145e8a50ea1b43285509a1141d562ab552a5d4b29551ca3546289510a1d43194322640ab15529852ca514928e518a28f41e63c4780cc196328648a915029c530a50f81ec3c0670ca1902f05d0b61642b05507e0f81e83c06c0d41a0330640c01782e05a0700d8190260480800f)]
theorem table143_0 : correct roots z143.1 d143_0 k143_0 = true := by decide +kernel
theorem single143_0 : fast roots z143.1 z143.2 d143_0 k143_0 1 = true := by decide +kernel
def q143_0 := quick z143.1 z143.2 d143_0 k143_0 2
theorem step143_0_0 : (pairRows.take 40).all q143_0 = true := by decide +kernel
theorem step143_0_1 : ((pairRows.drop 40).take 40).all q143_0 = true := by decide +kernel
theorem step143_0_2 : (((pairRows.drop 40).drop 40).take 40).all q143_0 = true := by decide +kernel
theorem step143_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q143_0 = true := by decide +kernel
theorem double143_0 : fast roots z143.1 z143.2 d143_0 k143_0 2 = true := by
  change pairRows.all q143_0 = true
  apply joinRows 40 step143_0_0
  apply joinRows 40 step143_0_1
  apply joinRows 40 step143_0_2
  exact step143_0_3
theorem checked143_0 : check roots z143.1 z143.2 d143_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table143_0 single143_0 double143_0
theorem pass143 : certify roots z143.1 z143.2 d143_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked143_0,Bool.and_self]
  · decide +kernel
theorem ready143 : ready (base roots) (OddTwo.Small.colour z143.1) z143.2 := word lab tri pass143
def batch : Palette := [z140, z141, z142, z143]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready140
  · exact ready141
  · exact ready142
  · exact ready143
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B140
