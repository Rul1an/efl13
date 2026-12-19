module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B144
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

def z144 : ℕ × Shade := ((recBits% 11 0x7214829010420540980d0160238344488108a0a4128210320528244888910210418600a21422804c89810a188308520a012c228440640a412017), 4)
def d144_0 : Data := ⟨![[(7, 0), (8, 8), (6, 6), (1, 5), (3, 3)], [(5, 0), (6, 3), (8, 2), (7, 1), (2, 6)], [(4, 0), (3, 8), (6, 5), (5, 6), (7, 3)], [(4, 7), (2, 0), (8, 3), (0, 5)]], ![[[136], [258], [136, 258]], [[132], [260]], [[24], [136], [48, 136]], [[3], [5], [17], [20], [68], [257], [260], [288], [17, 68], [17, 132], [17, 260], [20, 257], [20, 258], [68, 288], [132, 257]]]⟩
def d144_1 : Data := ⟨![[(5, 6), (4, 7), (7, 0), (3, 8), (6, 3)], [(6, 5), (2, 6), (8, 3), (7, 1), (4, 0)], [(0, 5), (3, 3), (6, 6), (2, 0), (8, 2)], [(1, 5), (7, 3), (5, 0), (8, 8)]], ![[[24], [40]], [[20], [260], [80, 260]], [], [[3], [18], [130], [136], [258], [288], [17, 288], [129, 288], [130, 288], [132, 288]]]⟩
def k144_0 : Cache := ![(recBits% 11 0x6d25a2b414628bd16a2943a85509a1141e82aaa552a614ba9652aa394628b512a2143194326644c81582ae554aa14e296528a494828c5147a0f31e43c4780cb194324640a915029c530a50f61e43c0680cc1943205e0b81682c0570ac1541f83e07a0f01a0330640c01782e05a0740e01b03204c08810),(recBits% 11 0xda4b476868ad14a1b42e85509a1141a82aac554aa554295528a394628b514a1d4328532864cc81572ac550a714c294524a414728a3d0790f119832c650c91522a05307b0f41e43c0670cc1943205e0ba1702d85a0b21602b85507e0f81e83c06c0d4198320620bc1702d03806c0d01902604808810),(recBits% 11 0x6d25a1b414628bd16a2b4528750ca1742a84d08a0f41a82aab550a5d4b295528a354628b514a1d4328532864cc89582ae554aa14e29a52ca5149290518a28f41e43c4660ca1902a4538a614a1f03d0680ce1942f05d0b81602b8560800fc1f03c06c0d41a0320620c01782d03a0700d81902604808810),(recBits% 11 0x3686d0517a2943685d0aa0caa954aa852ea594a28d518a2d43a8650a64cc91912ae558a694c296528a394628a3cc790f1196328648a714c2943d87a0f21982e85c0b61581f83e0780d41a0330640bc1702d0360640880f)]
theorem table144_0 : correct roots z144.1 d144_0 k144_0 = true := by decide +kernel
theorem single144_0 : fast roots z144.1 z144.2 d144_0 k144_0 1 = true := by decide +kernel
def q144_0 := quick z144.1 z144.2 d144_0 k144_0 2
theorem step144_0_0 : (pairRows.take 40).all q144_0 = true := by decide +kernel
theorem step144_0_1 : ((pairRows.drop 40).take 40).all q144_0 = true := by decide +kernel
theorem step144_0_2 : (((pairRows.drop 40).drop 40).take 40).all q144_0 = true := by decide +kernel
theorem step144_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q144_0 = true := by decide +kernel
theorem double144_0 : fast roots z144.1 z144.2 d144_0 k144_0 2 = true := by
  change pairRows.all q144_0 = true
  apply joinRows 40 step144_0_0
  apply joinRows 40 step144_0_1
  apply joinRows 40 step144_0_2
  exact step144_0_3
theorem checked144_0 : check roots z144.1 z144.2 d144_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table144_0 single144_0 double144_0
def k144_1 : Cache := ![(recBits% 11 0xda4b4768ad0d18a2f45a8ad14a1d4368650ba1342283d05558aa55429852ea554a28e51aa2944a8850c64cc91902ae558aa14d29852ca514828e518a28f41e63c8660ca1522a0538a60f81e8340670cc1902f05c0b41602b8550800f81e83c06c0d0198320620bc1702d03a06c0d0190260480800f),(recBits% 11 0x1b4968ed0d18a2943a86d0aa1342283505558aa954a9852ca514728c516a2944a8750a64cc91912b055cab14e29852ca494828e518790f11e0330658ca192320548a814e2985287b0f41e0338660ba1702d85a0b01582a84007e0f81e03606a0d0198320620bc1702d03a0700d8190240440800f),(recBits% 11 0x1b4768ad0d16a2b45286d0ba1542283d06558aad5529652aa514728d518a2d45289510a18c9991320560aa95429c534a594a292520a30f41e63c8788f019832c650c815029c5307c0f61e0340660ca1782e85c0b61682c8580ae1001f03c06a0d0190310600bc0e81b03404c08810),(recBits% 11 0x36868b515a2943285d07a0d41555aaa52ea594a28d518a2143a85326648c89902ae558aa95429a530a594828e518a28f31e23c0658c91902a0530a50f61e83c8780ce1983285c0b61602b85507e0f81e83c06a0d01983005e0b81681b03406409010)]
theorem table144_1 : correct roots z144.1 d144_1 k144_1 = true := by decide +kernel
theorem single144_1 : fast roots z144.1 z144.2 d144_1 k144_1 1 = true := by decide +kernel
def q144_1 := quick z144.1 z144.2 d144_1 k144_1 2
theorem step144_1_0 : (pairRows.take 40).all q144_1 = true := by decide +kernel
theorem step144_1_1 : ((pairRows.drop 40).take 40).all q144_1 = true := by decide +kernel
theorem step144_1_2 : (((pairRows.drop 40).drop 40).take 40).all q144_1 = true := by decide +kernel
theorem step144_1_3 : (((pairRows.drop 40).drop 40).drop 40).all q144_1 = true := by decide +kernel
theorem double144_1 : fast roots z144.1 z144.2 d144_1 k144_1 2 = true := by
  change pairRows.all q144_1 = true
  apply joinRows 40 step144_1_0
  apply joinRows 40 step144_1_1
  apply joinRows 40 step144_1_2
  exact step144_1_3
theorem checked144_1 : check roots z144.1 z144.2 d144_1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table144_1 single144_1 double144_1
theorem pass144 : certify roots z144.1 z144.2 d144_0 [d144_1] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked144_0,checked144_1,Bool.and_self]
  · decide +kernel
theorem ready144 : ready (base roots) (OddTwo.Small.colour z144.1) z144.2 := word lab tri pass144
def batch : Palette := [z144]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact ready144
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B144

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B145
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

def z145 : ℕ × Shade := ((recBits% 11 0x721d21a4120a04405702889102124148250214222042c831051843005009a132260310610a21402484608a1101982602c0500680c), 8)
def d145_0 : Data := ⟨![[(6, 7), (7, 3), (2, 6), (3, 2), (4, 0)], [(8, 6), (2, 2), (1, 5), (3, 7), (5, 3)], [(8, 5), (7, 7), (5, 6), (6, 0), (4, 1)], [(1, 4), (8, 7), (7, 0), (6, 5)]], ![[[20], [24]], [], [[48]], [[10], [80], [130], [132], [136], [258], [260], [288], [80, 260], [136, 258], [136, 288]]]⟩
def d145_1 : Data := ⟨![[(8, 5), (1, 4), (3, 2), (6, 7), (7, 3)], [(2, 6), (1, 5), (8, 7), (5, 3), (6, 0)], [(5, 6), (7, 7), (4, 0), (2, 2), (6, 5)], [(7, 0), (8, 6), (3, 7), (4, 1)]], ![[[136], [80, 136]], [[260], [3, 260], [48, 260]], [[48], [48, 132]], [[10], [17], [24], [40], [129], [130], [136], [258], [260], [17, 130], [17, 260], [24, 33], [24, 129], [24, 132], [24, 260], [40, 130], [40, 260], [136, 258]]]⟩
def d145_2 : Data := ⟨![[(2, 2), (7, 0), (6, 5), (8, 7), (1, 4)], [(4, 1), (6, 0), (5, 3), (8, 6), (7, 7)], [(1, 5), (3, 2), (5, 6), (6, 7), (7, 3)], [(8, 5), (4, 0), (2, 6), (3, 7)]], ![[[132], [260], [80, 260]], [], [[130], [136], [65, 136]], [[5], [10], [17], [20], [24], [48], [136], [260], [5, 10], [5, 24], [9, 260], [17, 260], [20, 136], [24, 257], [24, 258], [24, 260], [24, 288], [40, 260], [136, 260]]]⟩
def k145_0 : Cache := ![(recBits% 11 0x3692d1da2b436828bd15a2943a86d0ca1742a84d07a0d415562aa550a614ba9451ca3545289510a1d42993324644ac1572aa538a694c296524a41461e63c8788f0198328648c815029c530a50f21e0338640b816c2d0580ae1582003d0780d0198320620bc1702d03a0700d0190260480880f),(recBits% 11 0x368ed15a1a3145e8b50ea1b42e84d08a0eab154aa8530a5d4b29451ca3545a89510a1d4328532864cc9191320560ab9562a8538a694b294524a414728c3cc788f0194324640a814e2985287c0f41e4338660c81782e85a0b215c2b0550800f81e0360660c81882f05c0b40e81c0320480800f),(recBits% 11 0x1b4968ed0d18a2d45686d0ca1742684507a0cab155aaa530a5d4b29451ca354528850ea14c9191320558aa95429c530a594a292518a28f31e232c648c81522985287b0f21e0338660ca1902e85c0b61682c0570aa1001f83e07a0f01b0340660c81883005e0b81681d03806c0d0130240440800f),(recBits% 11 0x368ed1517a2943686508a0f41554aa852ea5546a8b510a1942992322558aa95429852ca394628a3c8788f0196328648c81502985287b0f41e43c0670cc1943205d0b816c2c0570aa0fc1f03d0780d41983005e0b80d81a03204808810)]
theorem table145_0 : correct roots z145.1 d145_0 k145_0 = true := by decide +kernel
theorem single145_0 : fast roots z145.1 z145.2 d145_0 k145_0 1 = true := by decide +kernel
def q145_0 := quick z145.1 z145.2 d145_0 k145_0 2
theorem step145_0_0 : (pairRows.take 40).all q145_0 = true := by decide +kernel
theorem step145_0_1 : ((pairRows.drop 40).take 40).all q145_0 = true := by decide +kernel
theorem step145_0_2 : (((pairRows.drop 40).drop 40).take 40).all q145_0 = true := by decide +kernel
theorem step145_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q145_0 = true := by decide +kernel
theorem double145_0 : fast roots z145.1 z145.2 d145_0 k145_0 2 = true := by
  change pairRows.all q145_0 = true
  apply joinRows 40 step145_0_0
  apply joinRows 40 step145_0_1
  apply joinRows 40 step145_0_2
  exact step145_0_3
theorem checked145_0 : check roots z145.1 z145.2 d145_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table145_0 single145_0 double145_0
def k145_1 : Cache := ![(recBits% 11 0x1b4968ed1518a2f45a8ad0ea1b43284d08a0caad54a9752ca5146a8c514a2143a8650a650c91902b0558aa95429c530a514928e518a28f41e63c8788cc196324640a915029c530a50f81ec3c8780ce198328640bc1742d0590ae1582a84007e0f41e03606a0c81883005a0740e01b0340480880f),(recBits% 11 0x1b49686d0517a2b43a86d0aa1342283505558aad552a8530a5d4b29551ca3546289510a1d43285326648c89902ae558aa94d298528a414728c3d0790f0198328648c814e2985287c0f61e83c8680cc1942f05d0b81682c8580ac1542003f07c0f41a8340640c41802f05c0b40e81c03604c0880f),(recBits% 11 0x1b4968ed15a1a314568a50ea1b43285d0aa1341e83505556aa95429852ca514728d518a254428750a64cc89902ac554aa14d29852ca514828e518798f119832c650c91522a05307c0f61e4340650c81782d85a0b21602a84007c0f41e03606a0cc190310600bc1702d0360680c8130240440800f),(recBits% 11 0xda3b456828bd16a1942a84507a0aaad54a9752ca5546a8c50ea18c9191320558aa95429a530a594a29051ca28f21e23c0648c815029c530780cc1943205c0b61682b05507e0f41e0350660c01702d03806c0d0190240440800f)]
theorem table145_1 : correct roots z145.1 d145_1 k145_1 = true := by decide +kernel
theorem single145_1 : fast roots z145.1 z145.2 d145_1 k145_1 1 = true := by decide +kernel
def q145_1 := quick z145.1 z145.2 d145_1 k145_1 2
theorem step145_1_0 : (pairRows.take 40).all q145_1 = true := by decide +kernel
theorem step145_1_1 : ((pairRows.drop 40).take 40).all q145_1 = true := by decide +kernel
theorem step145_1_2 : (((pairRows.drop 40).drop 40).take 40).all q145_1 = true := by decide +kernel
theorem step145_1_3 : (((pairRows.drop 40).drop 40).drop 40).all q145_1 = true := by decide +kernel
theorem double145_1 : fast roots z145.1 z145.2 d145_1 k145_1 2 = true := by
  change pairRows.all q145_1 = true
  apply joinRows 40 step145_1_0
  apply joinRows 40 step145_1_1
  apply joinRows 40 step145_1_2
  exact step145_1_3
theorem checked145_1 : check roots z145.1 z145.2 d145_1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table145_1 single145_1 double145_1
def k145_2 : Cache := ![(recBits% 11 0x368ad0da0a3145a8650ba1542683d06558aad5429752ca354628a512a2143a85326644c81582ae554a694b294524a414628a3d0798f11e0330658ca192320548a814e2943e07b0f41e43c0680ce1983285d0b816c2c8570ac1542003f07c0f41a8340640c01782e05a0740e01a0240440800f),(recBits% 11 0xda4b436828c516a2943a8650ba1341e83505556aa954aa852ea594aa94518a2d4528850ea18ca193324560ab95629c534a614a29251ca28f41e63c4660cb1922a4540a50f81e83c8680ce1942f05d0b816c2c0570ac1001f83e07a0f01b0350680c81883005e0b81681d03806c0d0190260480800f),(recBits% 11 0xda4b47686d0518a2f45a8ad14a1d4368650ba1342283d05556aa94ba9652aa5146a8b510a1d43285328648c89902b0558aa95429c530a594928c5147a0f31e2330658c81522a0530a50f81ec3c0670cc1943205e0ba1702c8570ac1542003f07c0f01b0350680c41802f05a0740e01b03404808810),(recBits% 11 0x1b4768ad0d17a1b43285d08a0f419552a952ea554a28d516a294428750ca14c999232055caa95429a530a594a290518a28f31e4328648c815029c528780ce1902e85c0b415c2a83d0780d01902f05c0b40e01a0240440800f)]
theorem table145_2 : correct roots z145.1 d145_2 k145_2 = true := by decide +kernel
theorem single145_2 : fast roots z145.1 z145.2 d145_2 k145_2 1 = true := by decide +kernel
def q145_2 := quick z145.1 z145.2 d145_2 k145_2 2
theorem step145_2_0 : (pairRows.take 40).all q145_2 = true := by decide +kernel
theorem step145_2_1 : ((pairRows.drop 40).take 40).all q145_2 = true := by decide +kernel
theorem step145_2_2 : (((pairRows.drop 40).drop 40).take 40).all q145_2 = true := by decide +kernel
theorem step145_2_3 : (((pairRows.drop 40).drop 40).drop 40).all q145_2 = true := by decide +kernel
theorem double145_2 : fast roots z145.1 z145.2 d145_2 k145_2 2 = true := by
  change pairRows.all q145_2 = true
  apply joinRows 40 step145_2_0
  apply joinRows 40 step145_2_1
  apply joinRows 40 step145_2_2
  exact step145_2_3
theorem checked145_2 : check roots z145.1 z145.2 d145_2 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table145_2 single145_2 double145_2
theorem pass145 : certify roots z145.1 z145.2 d145_0 [d145_1, d145_2] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked145_0,checked145_1,checked145_2,Bool.and_self]
  · decide +kernel
theorem ready145 : ready (base roots) (OddTwo.Small.colour z145.1) z145.2 := word lab tri pass145
def batch : Palette := [z145]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact ready145
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B145

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B146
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

def z146 : ℕ × Shade := ((recBits% 11 0xe42c8348a904838150260440670488910a2042282d0320428644888909210414610c11802844c085108144280490880c81502904e0580a814), 4)
def d146_0 : Data := ⟨![[(7, 3), (5, 0), (2, 5), (6, 1), (8, 2)], [(7, 0), (3, 3), (5, 5), (0, 6), (8, 1)], [(2, 8), (7, 1), (6, 7), (4, 5), (8, 3)], [(3, 1), (5, 6), (6, 0), (1, 5)]], ![[[132], [260], [66, 260]], [[33], [129], [33, 260]], [[20], [80], [20, 136]], [[3], [10], [24], [40], [66], [68], [3, 40], [10, 65], [10, 80], [10, 260], [40, 66]]]⟩
def d146_1 : Data := ⟨![[(8, 1), (6, 0), (4, 5), (3, 3), (0, 6)], [(6, 1), (5, 6), (8, 2), (2, 5), (7, 3)], [(7, 1), (1, 5), (5, 0), (6, 7), (2, 8)], [(7, 0), (3, 1), (8, 3), (5, 5)]], ![[[17], [24], [17, 66]], [[68], [132]], [[130], [48, 130]], [[24], [33], [40], [129], [136], [260], [288], [24, 33], [24, 288], [33, 136], [40, 260], [136, 288]]]⟩
def k146_0 : Cache := ![(recBits% 11 0x6d1da2b4145e8a50da1942e85508a0f41a82aac556aa954a9752aa3946a8c516a2544286328648c89902b0554aa14e29852ca394628a3d0798f21e032c650c81522a05387c0f61e83c0680ce1942e85c0b61682c8570ac1542003f07a0f01b0350680cc190310600bc1702d03a0700d0190260480880f),(recBits% 11 0x1b47686d0517a2d45686d0ca1742a83d06a0aab155aaa530a5d4b29551ca354628b512a18ca193324644c81582ac554aa14e29a530a514928e518a28f41e63c4780cc196320548a50f81ec3d0680ce1983205e0ba1702d85a0ae1582a84007e0f81e0360680c81882f05a0740d81a03204c08810),(recBits% 11 0x368ed15a1a2f45a8ad0da1742a84507a0d415562ab550a614ba9651ca354628950ea14ca1912b055caa94d296528a494828c5147a0f11e0330658ca192320540a714c2943e07a0f21e0330650bc1702d85a0b215c2a84007e0f81e83606a0d0198320620c01782e03a0700d0130240440800f),(recBits% 11 0xda3b456828bd15a2943285d0aa1141e83505556aa954a9752ca554a28c516a2943a8650a64cc89902ae550a594a290518a28f31e43c0658ca15029c5287b0f219c330650c81702d85a0b015c2b03f07c0f41a03005e0b80e01b0340640800f)]
theorem table146_0 : correct roots z146.1 d146_0 k146_0 = true := by decide +kernel
theorem single146_0 : fast roots z146.1 z146.2 d146_0 k146_0 1 = true := by decide +kernel
def q146_0 := quick z146.1 z146.2 d146_0 k146_0 2
theorem step146_0_0 : (pairRows.take 40).all q146_0 = true := by decide +kernel
theorem step146_0_1 : ((pairRows.drop 40).take 40).all q146_0 = true := by decide +kernel
theorem step146_0_2 : (((pairRows.drop 40).drop 40).take 40).all q146_0 = true := by decide +kernel
theorem step146_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q146_0 = true := by decide +kernel
theorem double146_0 : fast roots z146.1 z146.2 d146_0 k146_0 2 = true := by
  change pairRows.all q146_0 = true
  apply joinRows 40 step146_0_0
  apply joinRows 40 step146_0_1
  apply joinRows 40 step146_0_2
  exact step146_0_3
theorem checked146_0 : check roots z146.1 z146.2 d146_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table146_0 single146_0 double146_0
def k146_1 : Cache := ![(recBits% 11 0x6d25a3b456868c517a2d43a86d0ca1742283d06558aa954aa8530a5d4b295528a3946a8c516a294428650a650c99902ae558aa14e298528a414728a3d0798f11e0330650c919029c530a50f81e0340650c81782e85b0b41602b04007c0f41e0340660c81782e05a0700d81a0320480880f),(recBits% 11 0x3692d1da0a314568a50ea1b42e85509a1141a82aab554aa554295528a354628b514a1d4328532864cc91912b0558a694c296524a41461e83cc790f019832c640a814e2943e07b0f41e43c0660ca1902f05d0b61682c8580ae1582003e07a0f01b0350680c81883005e0b81681d0360680c8130240440800f),(recBits% 11 0x368ed0da0a2f4568a50ea1942a84d08a0f41a82aac554aa54ba9652aa3546289510a1cc9191320558aa95429c530a514928e518a28f41e23c0660cb192320548a814c2943e07b0f21e0338660ca1902f05d0b81682c8580ae1581f83e07a0f01b0350680c81802f05c0b40d81a03204c0900f),(recBits% 11 0x6d0da0a2f45686d0ba1542283505556aa94ba9652aa354628b50ea18c9992322640ab9562aa550a694b294520a394628a3c8788f0194320530a50f61e8338650c81742e05b0b41602b85507e0f81e0350680c81802f05a0700d81a03204808810)]
theorem table146_1 : correct roots z146.1 d146_1 k146_1 = true := by decide +kernel
theorem single146_1 : fast roots z146.1 z146.2 d146_1 k146_1 1 = true := by decide +kernel
def q146_1 := quick z146.1 z146.2 d146_1 k146_1 2
theorem step146_1_0 : (pairRows.take 40).all q146_1 = true := by decide +kernel
theorem step146_1_1 : ((pairRows.drop 40).take 40).all q146_1 = true := by decide +kernel
theorem step146_1_2 : (((pairRows.drop 40).drop 40).take 40).all q146_1 = true := by decide +kernel
theorem step146_1_3 : (((pairRows.drop 40).drop 40).drop 40).all q146_1 = true := by decide +kernel
theorem double146_1 : fast roots z146.1 z146.2 d146_1 k146_1 2 = true := by
  change pairRows.all q146_1 = true
  apply joinRows 40 step146_1_0
  apply joinRows 40 step146_1_1
  apply joinRows 40 step146_1_2
  exact step146_1_3
theorem checked146_1 : check roots z146.1 z146.2 d146_1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table146_1 single146_1 double146_1
theorem pass146 : certify roots z146.1 z146.2 d146_0 [d146_1] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked146_0,checked146_1,Bool.and_self]
  · decide +kernel
theorem ready146 : ready (base roots) (OddTwo.Small.colour z146.1) z146.2 := word lab tri pass146
def z147 : ℕ × Shade := ((recBits% 11 0x348a40c8082102a04c0880ae09c0a2342482904205408508a094022241c610c014226c4308510818028850092118190310600a41402604a0580a00c), 4)
def d147_0 : Data := ⟨![[(1, 6), (5, 0), (7, 1), (4, 8), (8, 5)], [(2, 6), (6, 5), (0, 0), (7, 7), (5, 1)], [(8, 6), (3, 5), (6, 3), (2, 0), (7, 2)], [(8, 8), (4, 6), (6, 1), (3, 0)]], ![[[48], [130], [3, 48]], [[5], [33], [33, 68]], [[68], [9, 68]], [[9], [24], [65], [66], [80], [136], [260], [9, 260], [24, 65], [24, 257], [24, 258], [24, 288], [80, 136]]]⟩
def d147_1 : Data := ⟨![[(4, 8), (1, 6), (7, 7), (6, 1), (5, 0)], [(6, 3), (8, 6), (3, 5), (2, 0), (7, 1)], [(3, 0), (8, 8), (2, 6), (6, 5), (5, 1)], [(7, 2), (8, 5), (4, 6), (0, 0)]], ![[[66], [80], [66, 136]], [[260], [10, 260]], [[260], [66, 260]], [[5], [9], [18], [48], [129], [130], [257], [5, 18], [9, 130], [20, 257], [24, 257], [48, 129], [48, 257], [80, 257]]]⟩
def k147_0 : Cache := ![(recBits% 11 0x6d1da2b4145e8ad14a1b43285d08a0f41a82aac552aa14c29752aa5146a8b512a2143285328648c89902b055cab1552a8538a694c29251ca31451e43c0660cb194320548a814e2943e0790f01a0330650c81782e05b0b215c2b0550800fc1f03d0780d81a8340660c41802f05c0700d81a03204c09010),(recBits% 11 0x6d1da2b436828bd16a2b43a8650ba1542684506a0aab1552a9550a614b29551ca314528950ca14ca192320560ab95629c534a5149290514798f21e032c650c91902985287b0f41e43c0680ce1983285e0ba1702d85a0b21602b0550800f81e83606a0d0198320620c01701d0380480800f),(recBits% 11 0x3692d1da1a3145a8ad0ea1b43285d08a0f41955aaa550a594aa9451aa314528850ca14ca193322640aa95429c52ca5149290518a28f41e63c8780cb194320548a814e2985287c0f61e83c0680ca1902e85c0b61682c8580ae1582a84007c0f01b0350640c41802f03a06c0c8130240440800f),(recBits% 11 0xda3b456868bd15a1b43285d08a0f419552a952ea594aa9451aa3145a8a510a1d43285326640ab9552a852ca514828c3cc790f0194324640a814e298528780ce1983205d0b81682c0570aa0f81e83c0680cc1902f05a0700d81a0320480800f)]
theorem table147_0 : correct roots z147.1 d147_0 k147_0 = true := by decide +kernel
theorem single147_0 : fast roots z147.1 z147.2 d147_0 k147_0 1 = true := by decide +kernel
def q147_0 := quick z147.1 z147.2 d147_0 k147_0 2
theorem step147_0_0 : (pairRows.take 40).all q147_0 = true := by decide +kernel
theorem step147_0_1 : ((pairRows.drop 40).take 40).all q147_0 = true := by decide +kernel
theorem step147_0_2 : (((pairRows.drop 40).drop 40).take 40).all q147_0 = true := by decide +kernel
theorem step147_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q147_0 = true := by decide +kernel
theorem double147_0 : fast roots z147.1 z147.2 d147_0 k147_0 2 = true := by
  change pairRows.all q147_0 = true
  apply joinRows 40 step147_0_0
  apply joinRows 40 step147_0_1
  apply joinRows 40 step147_0_2
  exact step147_0_3
theorem checked147_0 : check roots z147.1 z147.2 d147_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table147_0 single147_0 double147_0
def k147_1 : Cache := ![(recBits% 11 0xda3b45686d0518a2d4568a50ea1b42a84d08a0f41a82aac556aa54c29752aa514728d514a254428650a650c89582ac554aa14c294524a39461e63c8788cb194324640a814c2943e07a0f21a0338660ca1782e85c0b21602b8560800fc1e83c06c0d41a0320620c01782d03a0700d81a03204c0880f),(recBits% 11 0x1b4968ed1516a2943a86d0ca1542684507a0aaad54aa852ca554a28d516a294428750c650c9992322560ab15529c530a594929051ca30f41e63c4780cc196324640a915029c530a50f61e43c0680cc1942f05d0b816c2d0590b015c2b0550800f41e03606a0cc1883005a0740d0190240440800f),(recBits% 11 0x6d1da2b4145e8a50ea1b43285509a1141e82aac556aa94c29752aa514728c516a2944a8850ea1942994324644c81582aa550a714c296524a39451e43c4780cb194324540a714c2943d87a0f21a0338650c81782e85c0b61682c8580ae1582a84007e0f41b0350680cc1883005c0740d0190240440800f),(recBits% 11 0xda3b456828bd16a294368650aa0eaad552a952ea594aa8d518a1d43193322640ab9562aa530a594a28e518a28f31e032c650c914e2985287b0f21e0338650c81742d8560aa0fc1f03d0780d41a0330640b81681b0320440800f)]
theorem table147_1 : correct roots z147.1 d147_1 k147_1 = true := by decide +kernel
theorem single147_1 : fast roots z147.1 z147.2 d147_1 k147_1 1 = true := by decide +kernel
def q147_1 := quick z147.1 z147.2 d147_1 k147_1 2
theorem step147_1_0 : (pairRows.take 40).all q147_1 = true := by decide +kernel
theorem step147_1_1 : ((pairRows.drop 40).take 40).all q147_1 = true := by decide +kernel
theorem step147_1_2 : (((pairRows.drop 40).drop 40).take 40).all q147_1 = true := by decide +kernel
theorem step147_1_3 : (((pairRows.drop 40).drop 40).drop 40).all q147_1 = true := by decide +kernel
theorem double147_1 : fast roots z147.1 z147.2 d147_1 k147_1 2 = true := by
  change pairRows.all q147_1 = true
  apply joinRows 40 step147_1_0
  apply joinRows 40 step147_1_1
  apply joinRows 40 step147_1_2
  exact step147_1_3
theorem checked147_1 : check roots z147.1 z147.2 d147_1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table147_1 single147_1 double147_1
theorem pass147 : certify roots z147.1 z147.2 d147_0 [d147_1] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked147_0,checked147_1,Bool.and_self]
  · decide +kernel
theorem ready147 : ready (base roots) (OddTwo.Small.colour z147.1) z147.2 := word lab tri pass147
def batch : Palette := [z146, z147]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact ready146
  · exact ready147
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B146
