module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B16
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z16 : ℕ × Shade := ((recBits% 11 0x720e4084508609410817011813015048a5081432624c08510820c414820c6188288508a0124244440510940980d01903005c0700d), 0)
def d16 : Data := ⟨![[(3, 8), (4, 1), (5, 3), (7, 7), (8, 2)], [(1, 3), (4, 6), (5, 2), (6, 1), (8, 4)], [(0, 3), (3, 1), (5, 8), (6, 4), (7, 5)], [(2, 4), (3, 5), (6, 2), (7, 8), (8, 7)]], ![[[40], [20, 40], [40, 257]], [[18], [34], [34, 264]], [[9], [160], [160, 257]], [[260], [80, 260], [192, 260]]]⟩
def k16 : Cache := ![(recBits% 11 0x34ae95529a2f45a8ad14a1b43285d08a0f415e23c2782f0192321640a614b294512a1d4328532864cc914e29a530a594a29251ca31451983245c0b716a2d0570ad1541f03d87a0ce1983205e0ba1702d0310600bc1702204007c0f01d03806c0d0130240440800f),(recBits% 11 0x1a574aa94517a2d4568a50da1942e83d06a0af11e13c0646c859029852ca554a289510a1d43285328648c814e29852ca494728c514660cb1923205c0b71682b85587c0f61e83c0680ce1902e85c0600bc1702d0440841001f03a0700d81a03204c09011),(recBits% 11 0x1a594ae95528a2f45a8ad14a1d43685d0aa1342283bc2782f0190b2052ea594a28850ea18ca191320530a594a29251ca30cc1963205c0b716a2d0570ad1541f03d87a0f01a0338660ca1902f05c0b61681882f0440841001f03c0740e01a02604808810),(recBits% 11 0x34ae95528a2f45a8650ba1542283d06a0af11e0bc0648c8990a9852ca5544a8750ca14ca191320538a694a290518a28cb1943205c0b716c2d4570ad1582ac5507c0f61e83c0680ce1942f05d0b816c1883005e0841001f03a06c0d0130240440800f)]
theorem table16 : correct roots z16.1 d16 k16 = true := by decide +kernel
theorem single16 : fast roots z16.1 z16.2 d16 k16 1 = true := by decide +kernel
def q16 := quick z16.1 z16.2 d16 k16 2
theorem step16_0 : (pairRows.take 40).all q16 = true := by decide +kernel
theorem step16_1 : ((pairRows.drop 40).take 40).all q16 = true := by decide +kernel
theorem step16_2 : ((pairRows.drop 40).drop 40).all q16 = true := by decide +kernel
theorem double16 : fast roots z16.1 z16.2 d16 k16 2 = true := by
  change pairRows.all q16 = true
  apply joinRows 40 step16_0
  apply joinRows 40 step16_1
  exact step16_2

theorem tray16 : OddFour.Cells.check roots z16.1 z16.2 d16 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table16 single16 double16
theorem pass16 : certifyFull roots z16.1 z16.2 d16 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray16,by decide +kernel⟩
theorem ready16 : readyFull (base roots) (OddTwo.Small.colour z16.1) z16.2 := wordFull lab tri pass16
def z17 : ℕ × Shade := ((recBits% 11 0x720582b0108a10c1182101d81301600a0d14a1240a810a1141210414630a012424445089110188300520a21402484804c0941201b02c0500700d), 6)
def d17 : Data := ⟨![[(0, 0), (4, 8), (5, 2), (6, 4), (8, 7)], [(2, 1), (3, 8), (4, 2), (5, 0), (6, 3)], [(0, 1), (1, 5), (2, 2), (3, 3), (8, 4)], [(3, 4), (4, 0), (5, 3), (6, 8), (7, 5)]], ![[[65], [257], [20, 65]], [[40], [18, 40], [40, 65]], [[5], [260], [66, 260]], [[24], [160], [24, 160]]]⟩
def k17 : Cache := ![(recBits% 11 0xd2ba554a694517a2d4568a50da1942e84507784f05e0324646c814c29652aa5144a8850ea18ca192320538a614b294524a30cc196324640b816e2d45a0ad1562a83e07b0f41e0338660c81782e85c0b40c01782e0440841001e03a0700d81a02604808810),(recBits% 11 0xd2ca574aa94517a2d4568750ca1742a84d08a0f415e1bc2782f0192322640a614ba9652aa2143a8650a64cc899029a530a594828c514660ca1702d85a8ae1582ac5507c0f61e0340670ca1742d85a0620c01782d0440841001d03806c0d0130240440800f),(recBits% 11 0x695529a514568a50da1942a84507a0cf11e1bc2782f0192323644c859029752aa5144a8750c650c9992322640a714d298524a4146198328648b816e2d45a0ae15a2b05507c0f41e0340670ca1902f05c0b40c41782e0440840f01d03804c09011),(recBits% 11 0x34b295d2aa534628bd15a2943a86d0ca1542683d06a0af09e0bc0642c814ba9652aa2143285328648c814e29852ca514928e518a28cc1963245c0b716a2d0570ad1562a83d87a0d019c330640bc1742d0310600bc1702204007c0f01c0360680c8130240440800f)]
theorem table17 : correct roots z17.1 d17 k17 = true := by decide +kernel
theorem single17 : fast roots z17.1 z17.2 d17 k17 1 = true := by decide +kernel
def q17 := quick z17.1 z17.2 d17 k17 2
theorem step17_0 : (pairRows.take 40).all q17 = true := by decide +kernel
theorem step17_1 : ((pairRows.drop 40).take 40).all q17 = true := by decide +kernel
theorem step17_2 : ((pairRows.drop 40).drop 40).all q17 = true := by decide +kernel
theorem double17 : fast roots z17.1 z17.2 d17 k17 2 = true := by
  change pairRows.all q17 = true
  apply joinRows 40 step17_0
  apply joinRows 40 step17_1
  exact step17_2

theorem tray17 : OddFour.Cells.check roots z17.1 z17.2 d17 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17 single17 double17
theorem pass17 : certifyFull roots z17.1 z17.2 d17 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray17,by decide +kernel⟩
theorem ready17 : readyFull (base roots) (OddTwo.Small.colour z17.1) z17.2 := wordFull lab tri pass17
def z18 : ℕ × Shade := ((recBits% 11 0x1c8360ac041281302203b02602a0115a1242081902a042644c49810820c314620a1114224440620c01482884a04c0940c814), 5)
def d18 : Data := ⟨![[(0, 2), (4, 7), (5, 8), (6, 3), (7, 4)], [(3, 1), (4, 8), (5, 4), (6, 2), (8, 6)], [(2, 3), (4, 1), (5, 6), (6, 8), (8, 7)], [(1, 6), (2, 8), (3, 4), (7, 3), (8, 1)]], ![[[65], [129], [34, 65]], [[40], [20, 40], [40, 257]], [[20], [20, 257]], [[258], [260], [192, 260]]]⟩
def k18 : Cache := ![(recBits% 11 0x69652ba554a694517a2d4568a50ea1942e85509a11419e13c1780c8d90b2052ea594aa94510a1cca192320538a614b29451ca30cc1963245c0b716a2d0570ad1541f03d87a0f01a0338660c81742e05a0620c01782e0440841001f03a0700d81a02604808810),(recBits% 11 0xd2ba554a68bd15a294368650ba1542283d05784f05e0324646c854c29752ca554a289510a1d43285328648c814e29852ca494628a330648b816e2d45a0ae15a2ac5507c0f61e8338660c81782e85a0600bc1702204007c0f01d03806c0d0130240440800f),(recBits% 11 0xd2ba554a694517a2d45686d0ca1741e83505788f05e0324646c814c29752ca554428750ca14ca192320538a614a29251ca314519832c648c81702dc5a8ad1562a83e07b0f41e0340670bc1742e05a0620c01702d0440841001f03a0700d8130240440800f),(recBits% 11 0x695d29a5145e8a50ca1742283d05788f09e0b22642c814c296528a2543a8650a650c9992322640a694c296524a414628a330658c91902e05b8b61682b8568ac1561f03d8790f01a0338660bc1742d8310600b8110210400700d81902604808810)]
theorem table18 : correct roots z18.1 d18 k18 = true := by decide +kernel
theorem single18 : fast roots z18.1 z18.2 d18 k18 1 = true := by decide +kernel
def q18 := quick z18.1 z18.2 d18 k18 2
theorem step18_0 : (pairRows.take 40).all q18 = true := by decide +kernel
theorem step18_1 : ((pairRows.drop 40).take 40).all q18 = true := by decide +kernel
theorem step18_2 : ((pairRows.drop 40).drop 40).all q18 = true := by decide +kernel
theorem double18 : fast roots z18.1 z18.2 d18 k18 2 = true := by
  change pairRows.all q18 = true
  apply joinRows 40 step18_0
  apply joinRows 40 step18_1
  exact step18_2

theorem tray18 : OddFour.Cells.check roots z18.1 z18.2 d18 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table18 single18 double18
theorem pass18 : certifyFull roots z18.1 z18.2 d18 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray18,by decide +kernel⟩
theorem ready18 : readyFull (base roots) (OddTwo.Small.colour z18.1) z18.2 := wordFull lab tri pass18
def z19 : ℕ × Shade := ((recBits% 11 0x360ac0c228230420540880ec0d4122942081902a0428450099131260420830c4124240458610c014c2502604a0540680c), 8)
def d19 : Data := ⟨![[(0, 5), (1, 7), (4, 6), (5, 3), (8, 2)], [(2, 4), (3, 5), (6, 2), (7, 6), (8, 7)], [(2, 6), (3, 1), (4, 7), (5, 2), (7, 5)], [(0, 0), (1, 6), (4, 2), (5, 7), (7, 3)]], ![[[3], [258], [24, 258]], [[264]], [[36], [132], [24, 36]], [[3], [129], [18, 129]]]⟩
def k19 : Cache := ![(recBits% 11 0x1a574aa94d28a2d4568a50da1942283d06788f0de13c1780c9191321640a614ba9652aa5144a8850e650c999129c534a614a292520a3946198328648c81702d85a8ae1582a83e0790f01a0338650c81782e85a0620c0170220420800f01c03606809811),(recBits% 11 0xd2ba5545e8b515a1b43285508a0f41a82bc4782f0192322642a614b29550ea1942994326640a714d296528a494828c330658ca1902e05b8b615c2b4560ab1541f03d87a0f01a0338660ca1782e85c0b60c41782d0440841001f03a0700d0130240440800f),(recBits% 11 0x34b295d2aa514628bd16a2b4368650ba1542684507a0d415e1bc2782f0191321640a5d4b28850ca14c9991320538a694c294524a414728c514660ca1902d85a8ae1582ac5507c0f61e0340670ca1782e85b0b40c41802f0440841001f03a06c0d0130240440800f),(recBits% 11 0xd2ca574aa94d28a2f45a8ad14a1d4368650aa1342283d06786f09e0bc0644c859029752ca554a28750c650c9991320538a694c294524a414728c330650c91702d85a8b415c2b05507b0f21e0340670ca1902f05d0b40c41802f0440841001d03806809011)]
theorem table19 : correct roots z19.1 d19 k19 = true := by decide +kernel
theorem single19 : fast roots z19.1 z19.2 d19 k19 1 = true := by decide +kernel
def q19 := quick z19.1 z19.2 d19 k19 2
theorem step19_0 : (pairRows.take 40).all q19 = true := by decide +kernel
theorem step19_1 : ((pairRows.drop 40).take 40).all q19 = true := by decide +kernel
theorem step19_2 : ((pairRows.drop 40).drop 40).all q19 = true := by decide +kernel
theorem double19 : fast roots z19.1 z19.2 d19 k19 2 = true := by
  change pairRows.all q19 = true
  apply joinRows 40 step19_0
  apply joinRows 40 step19_1
  exact step19_2

theorem tray19 : OddFour.Cells.check roots z19.1 z19.2 d19 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table19 single19 double19
theorem pass19 : certifyFull roots z19.1 z19.2 d19 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray19,by decide +kernel⟩
theorem ready19 : readyFull (base roots) (OddTwo.Small.colour z19.1) z19.2 := wordFull lab tri pass19
def batch : Palette := [z16, z17, z18, z19]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready16
  · exact ready17
  · exact ready18
  · exact ready19
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B16


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B20
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z20 : ℕ × Shade := ((recBits% 11 0x1c8760ac042282504605409811015802825028a50320540850498930214424630a3120148288500941201201a02c0500680c), 7)
def d20 : Data := ⟨![[(1, 8), (3, 5), (4, 1), (6, 4), (8, 3)], [(0, 6), (5, 3), (6, 8), (7, 4), (8, 1)], [(2, 8), (4, 3), (5, 2), (7, 5), (8, 0)], [(0, 8), (1, 1), (2, 2), (4, 6), (7, 3)]], ![[[18], [264], [18, 264]], [[160], [192], [3, 192]], [[132], [80, 132]], [[3], [3, 80], [3, 260]]]⟩
def k20 : Cache := ![(recBits% 11 0x695528a2f45a8ad14a1b43285d08a0f41a82bc4782f0192323644c859029852ea594aa94512a2143a8650a650c899029c530a594928e518a28cc1963285c0b716a2d0570ad1582ac3e07b0f01a0338650c81782e8310600b41102003e0740e01b03204808810),(recBits% 11 0xd2aa534a28bd16a2b4368650ba1542283d06782f0192322530a594aa94512a1d43194326644c814e29a52ca494828c330658c816e2d85a0ae15a2b05507c0f61e83c8780d019c330650c81782e85c0b61681802f05c0881001f03c0740e01b03404c09011),(recBits% 11 0xd2ba554a694517a2d45686d0ca1742a84506a0af11e13c1780c9190b2052ca5544a8750ca14ca193320538a694c296528a414728c514660cb1922e05b8b515a2ac5507b0f41e0340670cc1782e05a0620c01782e05a0881082003e0740d81a0260480880f),(recBits% 11 0xd2ca574aa94d28a314568a50ea1b43285509a11419e1bc2780c8990b2052ea554a28850ea18ca191320538a614a292520a394619832c650c91702dc5a0ae15a2b05507c0f41e43c0680ca1902f05c0b40c41802f0440840f01d03806809011)]
theorem table20 : correct roots z20.1 d20 k20 = true := by decide +kernel
theorem single20 : fast roots z20.1 z20.2 d20 k20 1 = true := by decide +kernel
def q20 := quick z20.1 z20.2 d20 k20 2
theorem step20_0 : (pairRows.take 40).all q20 = true := by decide +kernel
theorem step20_1 : ((pairRows.drop 40).take 40).all q20 = true := by decide +kernel
theorem step20_2 : ((pairRows.drop 40).drop 40).all q20 = true := by decide +kernel
theorem double20 : fast roots z20.1 z20.2 d20 k20 2 = true := by
  change pairRows.all q20 = true
  apply joinRows 40 step20_0
  apply joinRows 40 step20_1
  exact step20_2

theorem tray20 : OddFour.Cells.check roots z20.1 z20.2 d20 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table20 single20 double20
theorem pass20 : certifyFull roots z20.1 z20.2 d20 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray20,by decide +kernel⟩
theorem ready20 : readyFull (base roots) (OddTwo.Small.colour z20.1) z20.2 := wordFull lab tri pass20
def z21 : ℕ × Shade := ((recBits% 11 0xe42b070820941181302181301600a0940229408504a01322604288310518c31462091120220310610a209c0d0190300580700c), 4)
def d21 : Data := ⟨![[(0, 2), (3, 3), (6, 0), (7, 8), (8, 5)], [(0, 3), (2, 8), (3, 7), (6, 1), (8, 2)], [(2, 1), (4, 8), (5, 2), (7, 6), (8, 7)], [(1, 8), (4, 5), (5, 6), (6, 2), (7, 3)]], ![[[9], [257]], [[9], [264], [36, 264]], [[20], [260], [20, 192]], [[80], [160], [34, 80]]]⟩
def k21 : Cache := ![(recBits% 11 0x1a574aa94517a2d4568a50da1942a84506788f05e0322642c814c295528a2543a8632864cc814e29a52ca5149290518660cb1902e05b8b61682b8568ac1562a83e07b0f41e0340670cc1942f05d0b61681882f0440841001f03c0740e01b03404808810),(recBits% 11 0x34a694517a2d45286d0ca1742283d06788f05e0324646c8990b20530a5d4b294512a1d43194324644a714c296528a494728c330658c91902e05b8b615c2b0558aa0f81ec3c8780ce1983205e0ba1702d85a0620c01102103c0740e01b02604808810),(recBits% 11 0xd2ba554a68b515a1b43285d0aa1141e83505784f05e0324642c814c29652aa2543a8632864cc919029c534a614b294524a394628a330658c91902e05b8b515c2b45587c0f41e0340670bc1742e05a0620c01782d0420800f81d03806c0d0130240440800f),(recBits% 11 0xd2ca574aa94d28a3145e8ad14a1b43285d09a1141e83505784f05e0323640a5d4b295528a2143a8650a648c814e29852ca494628a330658c91902dc5a8b415c2b45587c0f61e0340660c81782e85c0620c01782e0440841001f03a0700d81a03204c09011)]
theorem table21 : correct roots z21.1 d21 k21 = true := by decide +kernel
theorem single21 : fast roots z21.1 z21.2 d21 k21 1 = true := by decide +kernel
def q21 := quick z21.1 z21.2 d21 k21 2
theorem step21_0 : (pairRows.take 40).all q21 = true := by decide +kernel
theorem step21_1 : ((pairRows.drop 40).take 40).all q21 = true := by decide +kernel
theorem step21_2 : ((pairRows.drop 40).drop 40).all q21 = true := by decide +kernel
theorem double21 : fast roots z21.1 z21.2 d21 k21 2 = true := by
  change pairRows.all q21 = true
  apply joinRows 40 step21_0
  apply joinRows 40 step21_1
  exact step21_2

theorem tray21 : OddFour.Cells.check roots z21.1 z21.2 d21 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table21 single21 double21
theorem pass21 : certifyFull roots z21.1 z21.2 d21 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray21,by decide +kernel⟩
theorem ready21 : readyFull (base roots) (OddTwo.Small.colour z21.1) z21.2 := wordFull lab tri pass21
def z22 : ℕ × Shade := ((recBits% 11 0x721641c8160211c1181502203301504a0514a2840e50c99131214414820a2142280490890c01482804a0920981201b0280380680c), 4)
def d22 : Data := ⟨![[(0, 2), (1, 1), (4, 3), (6, 5), (8, 0)], [(1, 0), (5, 5), (6, 7), (7, 1), (8, 3)], [(0, 6), (2, 7), (3, 0), (4, 2), (5, 8)], [(3, 2), (5, 3), (6, 0), (7, 5), (8, 6)]], ![[[65], [258], [65, 258]], [[258], [192, 258]], [[40], [18, 40]], [[160], [192]]]⟩
def k22 : Cache := ![(recBits% 11 0x34ae95529a5145e8b515a1942a84507a0cf11e13c1648c8d91321640a5d4b295528a254428750c650c899029c530a514928c330658ca1923205c0b716c2d45a0ae15a2b03e07b0f01a0328640bc1742d03105e0b8110210400780e81c03604c09011),(recBits% 11 0x695d2aa534a28bd16a2b45286d0ca1141e83505788f05e0324644c814c29652aa2543a8650a650c9991320538a694b290518a28cc1963205c0b716c2d0570ad1581f03d0790f01a0338660c81782e85c0b60c41802f05a0881082003e0740d81a03204c09010),(recBits% 11 0xd2ba534a28c516a2943a86d0ca1742a84d08a0f419e23c2782f0191b22642a614ba94510a1d43192322640a714d29852ca514929051ca30cb1902dc5b0b41582ac5507c0f21e0340660c81782e05b0620c0170210400780e81c03604c09011),(recBits% 11 0x34ae95529a2f45a8ad0ca1742a84507a0d415e23c1644c814c295528a2543a8650a650c9991320538a694b294524a414519832c650b816e2d85a0ae15a2b03e07b0f41e4340660ca1902e85c0b61681882f05c0881082003e0780e81c0360680c8130240440800f)]
theorem table22 : correct roots z22.1 d22 k22 = true := by decide +kernel
theorem single22 : fast roots z22.1 z22.2 d22 k22 1 = true := by decide +kernel
def q22 := quick z22.1 z22.2 d22 k22 2
theorem step22_0 : (pairRows.take 40).all q22 = true := by decide +kernel
theorem step22_1 : ((pairRows.drop 40).take 40).all q22 = true := by decide +kernel
theorem step22_2 : ((pairRows.drop 40).drop 40).all q22 = true := by decide +kernel
theorem double22 : fast roots z22.1 z22.2 d22 k22 2 = true := by
  change pairRows.all q22 = true
  apply joinRows 40 step22_0
  apply joinRows 40 step22_1
  exact step22_2

theorem tray22 : OddFour.Cells.check roots z22.1 z22.2 d22 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table22 single22 double22
theorem pass22 : certifyFull roots z22.1 z22.2 d22 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray22,by decide +kernel⟩
theorem ready22 : readyFull (base roots) (OddTwo.Small.colour z22.1) z22.2 := wordFull lab tri pass22
def z23 : ℕ × Shade := ((recBits% 11 0x1c85906c1c2284102a03405808c05802814548a51421340c5089890a2103104908911018c288500920941201802c0500700d), 3)
def d23 : Data := ⟨![[(1, 8), (3, 6), (5, 7), (6, 1), (7, 0)], [(0, 8), (5, 5), (6, 6), (7, 1), (8, 2)], [(1, 0), (2, 6), (4, 7), (7, 5), (8, 1)], [(0, 2), (3, 1), (4, 0), (5, 6), (6, 7)]], ![[[40], [6, 40], [40, 66]], [[160], [3, 160], [65, 160]], [[6], [260]], [[40], [65], [40, 257]]]⟩
def k23 : Cache := ![(recBits% 11 0x34b295d2aa5145e8b515a2943a86d0ca1742684506a0af09e0bc0646c859029752ca554428750ca14ca192322640a714c29651ca31451963205c0b716a2d0570ad1561f03d87a0d019c330650c81782e85c0b60c41802f05a0881001f03a0700d81a03204c09011),(recBits% 11 0x695d2aa5145e8b515a294368650ba1542283d06788f05e0322640a614b295512a1d43194326644c814e29a528a494828c330658ca1902e05b8b61682b8568ac1541f03d87a0f21a0338660ca1902e85c0b61681883005e0b81102003e0780e81c03604c09010),(recBits% 11 0x1a554a694517a2d4368650ba1141a82bc4784f05e0324644c859029852ca5144a8750ca14ca193322640a714c296524a414728c330658ca1922e05b8b61682b8568ac1561f03d8790f01a0338640bc1742d8310600bc1702d0420800e81b03204c09011),(recBits% 11 0x34b295d2aa514628bd15a2943a86d0ca1742a84507a0cf0de13c1780c9191321530a5d4b295528a254428750c64cc899029a530a594a290518660c81702d85a8b415c2b0558aa0f81ec3c0680ce1943205e0ba16c1883005e0881082003c0740e01b03404c08810)]
theorem table23 : correct roots z23.1 d23 k23 = true := by decide +kernel
theorem single23 : fast roots z23.1 z23.2 d23 k23 1 = true := by decide +kernel
def q23 := quick z23.1 z23.2 d23 k23 2
theorem step23_0 : (pairRows.take 40).all q23 = true := by decide +kernel
theorem step23_1 : ((pairRows.drop 40).take 40).all q23 = true := by decide +kernel
theorem step23_2 : ((pairRows.drop 40).drop 40).all q23 = true := by decide +kernel
theorem double23 : fast roots z23.1 z23.2 d23 k23 2 = true := by
  change pairRows.all q23 = true
  apply joinRows 40 step23_0
  apply joinRows 40 step23_1
  exact step23_2

theorem tray23 : OddFour.Cells.check roots z23.1 z23.2 d23 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table23 single23 double23
theorem pass23 : certifyFull roots z23.1 z23.2 d23 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray23,by decide +kernel⟩
theorem ready23 : readyFull (base roots) (OddTwo.Small.colour z23.1) z23.2 := wordFull lab tri pass23
def batch : Palette := [z20, z21, z22, z23]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready20
  · exact ready21
  · exact ready22
  · exact ready23
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B20


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B24
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z24 : ℕ × Shade := ((recBits% 11 0x390b20e40b056021141381502602c04602a09142124228190214128042c83105208314508a0124244480620c21482504804e0640a00e), 3)
def d24 : Data := ⟨![[(0, 6), (3, 2), (4, 1), (6, 4), (8, 0)], [(2, 5), (4, 0), (5, 6), (6, 1), (7, 8)], [(3, 7), (5, 8), (6, 6), (7, 0), (8, 1)], [(1, 7), (3, 5), (4, 8), (5, 1), (8, 2)]], ![[[24], [264], [5, 264]], [[132]], [], [[18]]]⟩
def k24 : Cache := ![(recBits% 11 0x1a554a28bd16a2b45286d0ca1742283d06788f09e0324644c859029852ea594aa89510a1d43194322640a714c296528a494728c330658ca1902e05b8b616a2d0568ac1562a83e07b0d01943205e0ba16c2d0310600bc110210400780e81c03404c08810),(recBits% 11 0xd2ca574aa94d28a2f45a8ad0ea1b42e85509a1141e83505784f05e0323642c814ba95510a1d43194324640a614b294524a394628a330658c91902e05b8b515c2b45507c0f61e0340670cc1782e85c0600bc1702d0440841001f03a06c0d0130240440800f),(recBits% 11 0x34ae95529a2f45a8a50da1742a84507a0d415e23c1780c9191320530a554a28950ea1942994326644c814e29a528a494828c330658ca1702dc5b0ae1582a83e07b0f21a0338660ca1902f05d0b816c2d0310600bc1102104007c0f01c0360680c8130240440800f),(recBits% 11 0xd2ba554a28bd15a294368650ba1141e83505786f09e0bc0648c8990b20530a5d4b295528a254428750a650c9991320538a694b292520a3946198328640b816c2d4570ac1561f03d8780d019c328640bc1741883005a0841001f03a06c0d01902604808810)]
theorem table24 : correct roots z24.1 d24 k24 = true := by decide +kernel
theorem single24 : fast roots z24.1 z24.2 d24 k24 1 = true := by decide +kernel
def q24 := quick z24.1 z24.2 d24 k24 2
theorem step24_0 : (pairRows.take 40).all q24 = true := by decide +kernel
theorem step24_1 : ((pairRows.drop 40).take 40).all q24 = true := by decide +kernel
theorem step24_2 : ((pairRows.drop 40).drop 40).all q24 = true := by decide +kernel
theorem double24 : fast roots z24.1 z24.2 d24 k24 2 = true := by
  change pairRows.all q24 = true
  apply joinRows 40 step24_0
  apply joinRows 40 step24_1
  exact step24_2

theorem tray24 : OddFour.Cells.check roots z24.1 z24.2 d24 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table24 single24 double24
theorem pass24 : certifyFull roots z24.1 z24.2 d24 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray24,by decide +kernel⟩
theorem ready24 : readyFull (base roots) (OddTwo.Small.colour z24.1) z24.2 := wordFull lab tri pass24
def z25 : ℕ × Shade := ((recBits% 11 0x1c85902114218250460840880ec05802825028ad031432644288410620a314510a0120224440620c2180290510940900c8150280380680c), 1)
def d25 : Data := ⟨![[(1, 6), (2, 8), (3, 0), (5, 4), (6, 2)], [(0, 0), (3, 3), (5, 8), (6, 7), (8, 4)], [(0, 5), (1, 0), (4, 3), (7, 7), (8, 2)], [(2, 5), (4, 0), (5, 7), (7, 2), (8, 3)]], ![[[6], [6, 40]], [[257], [24, 257], [192, 257]], [[3]], [[132], [260], [34, 132]]]⟩
def k25 : Cache := ![(recBits% 11 0x34b295d29a3145e8b514a1d4368650ba1342283d05786f09e0bc0648c8990a9852ea5144a8750ca14c9992320534a614b29051ca30cc1923205c0b61682b8560ab0f81ec3c8780d019c3305e0b816c1883005c0b41082003a0700d81902604808810),(recBits% 11 0x1a574aa94516a2b45286d0ca1742a84506788f09e0324646c859029852ea594aa8850ea18ca191320538a614b294524a394619832c640b816e2d45a0ae15a2a83e07a0f01a0338660ca1902e85c0b61681883005e0881082003e0780e81c03604c08810),(recBits% 11 0x34ae95529a5145a8ad14a1b43285508a0f419e23c1780c9191321640a614b294512a1d43194326644c814e29a530a494828e518660cb1943245c0b716c2d45a0ae15a2a83e0790f01a0338650c81782e85a0620c01782e0420800f01d03806809811),(recBits% 11 0xd2ba554a694517a2b4368650ba1542283d06a0af09e0bc0648c859029852ca2543a8650a650c9992320538a694c296524a414728c514660cb1922e05b8b515a2ac5507c0f61e0340670cc1782e85c0b40c41802f05c0b41102003e0700d81a0260480800f)]
theorem table25 : correct roots z25.1 d25 k25 = true := by decide +kernel
theorem single25 : fast roots z25.1 z25.2 d25 k25 1 = true := by decide +kernel
def q25 := quick z25.1 z25.2 d25 k25 2
theorem step25_0 : (pairRows.take 40).all q25 = true := by decide +kernel
theorem step25_1 : ((pairRows.drop 40).take 40).all q25 = true := by decide +kernel
theorem step25_2 : ((pairRows.drop 40).drop 40).all q25 = true := by decide +kernel
theorem double25 : fast roots z25.1 z25.2 d25 k25 2 = true := by
  change pairRows.all q25 = true
  apply joinRows 40 step25_0
  apply joinRows 40 step25_1
  exact step25_2

theorem tray25 : OddFour.Cells.check roots z25.1 z25.2 d25 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table25 single25 double25
theorem pass25 : certifyFull roots z25.1 z25.2 d25 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray25,by decide +kernel⟩
theorem ready25 : readyFull (base roots) (OddTwo.Small.colour z25.1) z25.2 := wordFull lab tri pass25
def z26 : ℕ × Shade := ((recBits% 11 0x1c870820940a81101a02c04600a091522945084503204284504a013126042c830c618a284490901122203105004e0680c80d), 4)
def d26 : Data := ⟨![[(0, 3), (1, 1), (3, 0), (6, 2), (8, 6)], [(2, 8), (3, 6), (4, 3), (6, 5), (7, 0)], [(0, 1), (4, 5), (5, 7), (7, 6), (8, 2)], [(2, 7), (3, 5), (4, 2), (6, 6), (8, 3)]], ![[[3], [264], [3, 264]], [], [[129], [257], [40, 129]], [[80], [80, 258], [80, 264]]]⟩
def k26 : Cache := ![(recBits% 11 0x34ae94517a2d4568a50da1942a84507a0cf11e13c0648c8d91321640a614b295528a254428750c650c9191320538a614a29251ca30cc1923205c0b716c2d45a0ae15a2b03e07b0f21e0340670cc1902f05d0b40c41802e0420800f01d03806809811),(recBits% 11 0x69652ba554a28c517a2d4568750ca1742a84d08a0f41a82bc2782f0191b22642c814ba9652aa1d43285328644c814e29852ca494728c514660cb1943205c0b616a2b8568ab1541f03d8780d019c3285d0b61681883005e0881082003806c0d0130240440800f),(recBits% 11 0x34ae95529a2f45a8ad14a1b43285508a0cf11e13c1648c859029652aa5144a8732864cc814e29a530a594a292520a3946196324640b816e2d0570ad1562a83e07b0f41e0340670cc1782e85c0b40c41802f05c0881001f03c0740e01b03404808810),(recBits% 11 0xd2ba554a28bd16a2b4368650aa1141e833c4784f05e0324646c8990b20530a5d4aa89510a1d42994322538a614b294524a394628a330658c81702dc5b0ad1582ac5507c0f61e0340670ca1782e85b0b40c41802f05a0881001f03a0700d81a0260480800f)]
theorem table26 : correct roots z26.1 d26 k26 = true := by decide +kernel
theorem single26 : fast roots z26.1 z26.2 d26 k26 1 = true := by decide +kernel
def q26 := quick z26.1 z26.2 d26 k26 2
theorem step26_0 : (pairRows.take 40).all q26 = true := by decide +kernel
theorem step26_1 : ((pairRows.drop 40).take 40).all q26 = true := by decide +kernel
theorem step26_2 : ((pairRows.drop 40).drop 40).all q26 = true := by decide +kernel
theorem double26 : fast roots z26.1 z26.2 d26 k26 2 = true := by
  change pairRows.all q26 = true
  apply joinRows 40 step26_0
  apply joinRows 40 step26_1
  exact step26_2

theorem tray26 : OddFour.Cells.check roots z26.1 z26.2 d26 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table26 single26 double26
theorem pass26 : certifyFull roots z26.1 z26.2 d26 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray26,by decide +kernel⟩
theorem ready26 : readyFull (base roots) (OddTwo.Small.colour z26.1) z26.2 := wordFull lab tri pass26
def z27 : ℕ × Shade := ((recBits% 11 0x1c8560e0941182102202c04604c05802804528a1032052824c89890a210318628c41422444808a0c01482802604806c0a00d), 1)
def d27 : Data := ⟨![[(1, 6), (3, 4), (4, 8), (7, 2), (8, 5)], [(2, 2), (3, 7), (4, 6), (5, 0), (7, 8)], [(0, 8), (1, 7), (5, 6), (6, 4), (8, 2)], [(0, 4), (3, 8), (4, 3), (5, 5), (8, 6)]], ![[], [[40], [132], [40, 129]], [[3], [34], [34, 257]], [[9], [257], [40, 257]]]⟩
def k27 : Cache := ![(recBits% 11 0x695d2aa5145e8b515a294368650ba1141e83505788f09e0bc0648c8990b20530a594aa94512a1d43194322640a694c296524a414728c514660ca1902e05b8b616a2d0570ad1581f03d8780ce1943205e0ba16c1802f05a0881081f03a0700d81a03204c08810),(recBits% 11 0x1a594aa94518a2f45a8750da1942e85509a1141e83505786f09e0322642c814b295510a1942994326644a714d29852ca514928e518a28cc1942e05b0b515c2b0558aa0f81ec3c0680ce1942f05b0b40c41802f05a0841001f03a0700d81a02604808810),(recBits% 11 0xd2ba554a694517a2d45286d0ca1542283d06788f09e0324646c859029852ea594aa94512a2143192322640a714c294524a3946196324640b816e2d45a0ae1541f03d87a0f21e0340670cc1943205e0ba1702d0310600bc170220420800e81c03606809011),(recBits% 11 0x34ae95528a2f45a8ad14a1b43285d0aa11419e23c3784f05e0324644c859029852ea594aa94510a1d43194326644c814e29852ca514929051ca30cc1943205c0b51682b8560ab0f81ec3c0680ca1902f05d0b61681882f0440841001e03a0700d81a02604808810)]
theorem table27 : correct roots z27.1 d27 k27 = true := by decide +kernel
theorem single27 : fast roots z27.1 z27.2 d27 k27 1 = true := by decide +kernel
def q27 := quick z27.1 z27.2 d27 k27 2
theorem step27_0 : (pairRows.take 40).all q27 = true := by decide +kernel
theorem step27_1 : ((pairRows.drop 40).take 40).all q27 = true := by decide +kernel
theorem step27_2 : ((pairRows.drop 40).drop 40).all q27 = true := by decide +kernel
theorem double27 : fast roots z27.1 z27.2 d27 k27 2 = true := by
  change pairRows.all q27 = true
  apply joinRows 40 step27_0
  apply joinRows 40 step27_1
  exact step27_2

theorem tray27 : OddFour.Cells.check roots z27.1 z27.2 d27 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table27 single27 double27
theorem pass27 : certifyFull roots z27.1 z27.2 d27 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray27,by decide +kernel⟩
theorem ready27 : readyFull (base roots) (OddTwo.Small.colour z27.1) z27.2 := wordFull lab tri pass27
def batch : Palette := [z24, z25, z26, z27]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready24
  · exact ready25
  · exact ready26
  · exact ready27
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B24


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B28
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z28 : ℕ × Shade := ((recBits% 11 0x720581b0108a10411817019813005068a914a1142050c85109210418828c618a31050092122224310520a01242402503405c0700c), 8)
def d28 : Data := ⟨![[(0, 1), (3, 3), (6, 2), (7, 4), (8, 0)], [(0, 3), (1, 1), (4, 2), (5, 0), (8, 7)], [(1, 0), (2, 7), (4, 6), (6, 1), (7, 2)], [(2, 1), (4, 0), (5, 5), (6, 4), (7, 7)]], ![[[9], [129], [257]], [[18], [34], [34, 257]], [[66]], [[20], [192], [20, 66]]]⟩
def k28 : Cache := ![(recBits% 11 0xd2ba554a28bd15a294368650ba1541e833c4782f0192322642c814c296528a1d43194326644c814e29a52ca5149290518660cb1942e05b8b616a2d0570ad1562a83e07a0f01a0338660ca1902f05d0b8168188300440800f81e03a0700d81a02604808810),(recBits% 11 0xd2ba554a694517a2b45286d0ca1542283d06788f0de13c1780c9191321640a614ba9652aa2543a8632864cc899029a530a514929051ca30cc1943205c0b616a2d0570aa0f81ec3c8780d019c328640bc1741883005c0881082003c0740e01b03404c09011),(recBits% 11 0xd2ca574aa94d28a2f45a8a50ea1b43285d09a1141e83505784f05e0323644c859029752ca514428750c650c899029c530a494628a330650c91902e05b8b415a2b05587c0f61e43c0680ce1902f05d0b60c01782e05a0881082003a0700d81902604808810),(recBits% 11 0xd2ca574a694518a2f45a8ad0ea1b43285d0aa1341e83505782f0191b21640a5d4b295510a1d42994324640a614b294524a394628a330658c91702dc5a8ae15a2ac5507c0f41e0340670bc1742e05a0620c01782e05a0881001f03a0700d81a0260480800f)]
theorem table28 : correct roots z28.1 d28 k28 = true := by decide +kernel
theorem single28 : fast roots z28.1 z28.2 d28 k28 1 = true := by decide +kernel
def q28 := quick z28.1 z28.2 d28 k28 2
theorem step28_0 : (pairRows.take 40).all q28 = true := by decide +kernel
theorem step28_1 : ((pairRows.drop 40).take 40).all q28 = true := by decide +kernel
theorem step28_2 : ((pairRows.drop 40).drop 40).all q28 = true := by decide +kernel
theorem double28 : fast roots z28.1 z28.2 d28 k28 2 = true := by
  change pairRows.all q28 = true
  apply joinRows 40 step28_0
  apply joinRows 40 step28_1
  exact step28_2

theorem tray28 : OddFour.Cells.check roots z28.1 z28.2 d28 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table28 single28 double28
theorem pass28 : certifyFull roots z28.1 z28.2 d28 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray28,by decide +kernel⟩
theorem ready28 : readyFull (base roots) (OddTwo.Small.colour z28.1) z28.2 := wordFull lab tri pass28
def z29 : ℕ × Shade := ((recBits% 11 0xe42c8360e1142184102a04405604a0509211420815021422804c4840c618a310508a0124228448620a0124240240360580a00e), 3)
def d29 : Data := ⟨![[(0, 8), (3, 6), (4, 0), (7, 5), (8, 1)], [(2, 6), (3, 5), (4, 2), (7, 8), (8, 4)], [(1, 7), (3, 8), (5, 0), (6, 6), (7, 1)], [(0, 6), (1, 2), (4, 8), (5, 1), (6, 7)]], ![[[9], [9, 80]], [[24], [6, 24], [24, 132]], [[34], [66], [9, 34]], [[34], [66], [34, 80]]]⟩
def k29 : Cache := ![(recBits% 11 0xd2ba554a28bd15a2943285d0aa1141e833c4784f05e0324644c859029852ca554a28950ea18ca191320534a614b294524a414619832c650c81702dc5b0b51682b8568ac1541f03d8780ce1943205e0ba16c2d03005e0881082003e0740d81a02604808810),(recBits% 11 0x1a574aa94517a2d45686d0ca1542283505784f05e0324642c814c29652aa2543a8650a650c999029c534a614b294524a414728c514660cb1943205b8b616a2b8568ac1561ec3c0680ce1942f05d0b61681883005e0b41102003e0740e01b0240440800f),(recBits% 11 0x69652ba554628bd15a2943a86d0ca1742684507a0d415e13c1780c8d90b2052ea594aa8850ea1942994324644c814c296524a314519832c640b816e2d45a0ae1561f03d87a0f019c330650c81782e85c0b60c01782d0440841001d03806c0d01902604808810),(recBits% 11 0x1a574aa94d28a3145e8b515a2943a86d0ca1542684507786f09e0bc0648c899029752ca554a289510a1d43193322640a614a29051ca30cc194324640b816c2d45a0ae1581f03d8790f01a0328640bc1742d03105e0b81102103c0740e01b03404c09011)]
theorem table29 : correct roots z29.1 d29 k29 = true := by decide +kernel
theorem single29 : fast roots z29.1 z29.2 d29 k29 1 = true := by decide +kernel
def q29 := quick z29.1 z29.2 d29 k29 2
theorem step29_0 : (pairRows.take 40).all q29 = true := by decide +kernel
theorem step29_1 : ((pairRows.drop 40).take 40).all q29 = true := by decide +kernel
theorem step29_2 : ((pairRows.drop 40).drop 40).all q29 = true := by decide +kernel
theorem double29 : fast roots z29.1 z29.2 d29 k29 2 = true := by
  change pairRows.all q29 = true
  apply joinRows 40 step29_0
  apply joinRows 40 step29_1
  exact step29_2

theorem tray29 : OddFour.Cells.check roots z29.1 z29.2 d29 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table29 single29 double29
theorem pass29 : certifyFull roots z29.1 z29.2 d29 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray29,by decide +kernel⟩
theorem ready29 : readyFull (base roots) (OddTwo.Small.colour z29.1) z29.2 := wordFull lab tri pass29
def z30 : ℕ × Shade := ((recBits% 11 0x390b20e40b050420540880b01181301502a011421242081ca0133212318620a11242444808a112184300520a20980c81802a0380680c), 0)
def d30 : Data := ⟨![[(1, 8), (3, 5), (4, 2), (6, 7), (7, 4)], [(0, 1), (1, 4), (3, 7), (7, 2), (8, 8)], [(3, 6), (4, 4), (5, 8), (6, 3), (8, 2)], [(2, 4), (4, 8), (5, 1), (6, 5), (8, 6)]], ![[[66], [9, 66], [66, 132]], [[3], [9], [129]], [[24], [40], [40, 80]], [[20], [80], [260]]]⟩
def k30 : Cache := ![(recBits% 11 0x69652ba554a28c517a2d4568a50ea1b43284d08a0f41a82bc2782f0191b22642c814ba96528a2143a86328644c814e296524a394628a330658c81702d85a8b415c2b4560ab0f81ec3c0680ce1943205e0ba16c1802f05a0881082003e0740e01a03204c08810),(recBits% 11 0x1a574a694517a2d45686d0ca1542283d06788f09e0bc0648c8990b20530a594aa9450ea18ca193324644a714c294524a414728c330648c81702dc5a8b415c2b4560aa0f81ec3c8780d019c330650c81782e85c0b40c4180220420800f01d03606809812),(recBits% 11 0xd2ba554a68bd16a2b45286d0ca1742a83d06a0af11e13c1648c859029852ea594aa94512a2143285328648c814c296528a494728c514658c91702dc5a8b415c2b45587c0f41a0338660bc1742e05a0620c01782204007c0f01c0360680c8130240440800f),(recBits% 11 0x695d2aa534a28bd15a1942e85508a0f41a82bc2782f0192323642c814c29652aa254428750a650c814e29852ca514928e518a28cc196324640b816e2d4568ab1541f03d87a0f019c3305e0ba1702d0310600bc170220420800f81d03806c0d0130240440800f)]
theorem table30 : correct roots z30.1 d30 k30 = true := by decide +kernel
theorem single30 : fast roots z30.1 z30.2 d30 k30 1 = true := by decide +kernel
def q30 := quick z30.1 z30.2 d30 k30 2
theorem step30_0 : (pairRows.take 40).all q30 = true := by decide +kernel
theorem step30_1 : ((pairRows.drop 40).take 40).all q30 = true := by decide +kernel
theorem step30_2 : ((pairRows.drop 40).drop 40).all q30 = true := by decide +kernel
theorem double30 : fast roots z30.1 z30.2 d30 k30 2 = true := by
  change pairRows.all q30 = true
  apply joinRows 40 step30_0
  apply joinRows 40 step30_1
  exact step30_2

theorem tray30 : OddFour.Cells.check roots z30.1 z30.2 d30 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table30 single30 double30
theorem pass30 : certifyFull roots z30.1 z30.2 d30 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray30,by decide +kernel⟩
theorem ready30 : readyFull (base roots) (OddTwo.Small.colour z30.1) z30.2 := wordFull lab tri pass30
def z31 : ℕ × Shade := ((recBits% 11 0x390b2058084508609c0981101980b005028ad0921140c81502143264418828c51882484808a112220310610c01402504904a0640700c), 7)
def d31 : Data := ⟨![[(1, 4), (3, 5), (4, 0), (7, 1), (8, 2)], [(0, 1), (3, 3), (4, 4), (5, 8), (7, 0)], [(1, 1), (4, 2), (6, 5), (7, 4), (8, 0)], [(0, 8), (2, 3), (3, 1), (5, 4), (6, 2)]], ![[], [[40], [20, 40], [40, 257]], [[66], [66, 160]], [[9], [9, 36]]]⟩
def k31 : Cache := ![(recBits% 11 0xd2ba554a28bd16a2b45286d0ca1742283d06788f09e0bc0644c859029852ca554a28950ea1942994326644c814e29a52ca494828e518a28cc1963205c0b716c2d0570ad1582ac3e07b0f01a0328640bc1742d83005e0b41082003e0740e01a03204c09011),(recBits% 11 0x69652ba554a28c516a2b4528750da1942a84d08a0cf0de13c0644c859029752ca554a28850ea18ca191320534a614b294524a414728c328640b816c2d45a0ae1582ac5507c0f61e0340670ca1782e85b0b40c41802f0440841001f03c0700d81a02604808810),(recBits% 11 0xd2ba554a694517a2d4568a50da1942e83d06a0af11e0bc0648c899029852ca554a28950ea1942994326640a694b292520a3145196328648c81702dc5a8b415c2b4560ab0f81ec3d0780d019c3305e0ba1701883005e0b4110210400700d81a03204c09010),(recBits% 11 0x1a594ae94d28a3145e8b50ea1b43285509a0f419e1bc2780c8990b20530a5d4b294512a2143a86326648c894d29852ca514828e518660c91902e05b0b415c2b0558aa0f81ec3c8780d019c3205e0ba1702d85a0600b81082003c0740e01b02604808810)]
theorem table31 : correct roots z31.1 d31 k31 = true := by decide +kernel
theorem single31 : fast roots z31.1 z31.2 d31 k31 1 = true := by decide +kernel
def q31 := quick z31.1 z31.2 d31 k31 2
theorem step31_0 : (pairRows.take 40).all q31 = true := by decide +kernel
theorem step31_1 : ((pairRows.drop 40).take 40).all q31 = true := by decide +kernel
theorem step31_2 : ((pairRows.drop 40).drop 40).all q31 = true := by decide +kernel
theorem double31 : fast roots z31.1 z31.2 d31 k31 2 = true := by
  change pairRows.all q31 = true
  apply joinRows 40 step31_0
  apply joinRows 40 step31_1
  exact step31_2

theorem tray31 : OddFour.Cells.check roots z31.1 z31.2 d31 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table31 single31 double31
theorem pass31 : certifyFull roots z31.1 z31.2 d31 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray31,by decide +kernel⟩
theorem ready31 : readyFull (base roots) (OddTwo.Small.colour z31.1) z31.2 := wordFull lab tri pass31
def batch : Palette := [z28, z29, z30, z31]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready28
  · exact ready29
  · exact ready30
  · exact ready31
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B28
