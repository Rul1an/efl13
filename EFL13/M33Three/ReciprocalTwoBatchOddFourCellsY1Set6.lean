module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B96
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

def z96 : ℕ × Shade := ((recBits% 11 0x1c8148a90d2082502a0440770488910a1242081902a0422042c828c21822885009910a210310510a01282484808c110198290500580a80c), 0)
def d96_0 : Data := ⟨![[(4, 8), (1, 6), (7, 2), (0, 4), (8, 3)], [(6, 5), (8, 2), (5, 7), (1, 4), (7, 8)], [(5, 1), (6, 3), (8, 6), (3, 2), (2, 7)], [(6, 6), (7, 3), (3, 1), (5, 8), (4, 2)]], ![[[257], [136, 257]], [[66], [258], [129, 258]], [[68], [68, 136]], [[48], [136], [10, 48]]]⟩
def k96_0 : Cache := ![(recBits% 11 0x1b4768ad0da0a2d4568a50da1942a83d06558aad5429852ea554a28e51aa2944a8650a650c9992322560ab9562aa550a714d298524a31451e83cc790cc196328648c814e2985287c0f41e4338660ca1782e85c0b215c2b04007e0f81e8350680c81882f05c0b40e81b03204c0880f),(recBits% 11 0x6d25a3b414628b514a1d43284507a0aaad552a9550a5d4b295518a2d4528850ca14ca193324644ac1572ac554a614b292520a38f41e63c4780cc196324548a814c2943e07a0f21e0340670cc1943205e0b61682c8580ae1581f83e07a0f01b0340660c81883005e0b81681d03806c0d0190260440800f),(recBits% 11 0xda4b476868bd15a2943a86d0ba1542684506a0aab154aa852ea594aa9451ca354628b514a2143a8650a650c999232055cab14e29a530a514928e5147a0f31e2330650c91522a05387c0f41e43c0670cc1902e85c0b61682c8580ae1582a83e07a0f01b0340640c41782e05a0700d01902604808810),(recBits% 11 0x1b4968ad0da0a3145e8b515a2943a86d0ca1742a84d07a0d415562ab530a5d4b29451ca354628a512a2143a85326648c89582ae554a714c296520a39461e43c4660c91902a4538a50f61e43c0670cc1902e85c0b61682c0570ac1542003d0780d81a8320620c01702d03a0700d81a0260480800f)]
theorem table96_0 : correct roots z96.1 d96_0 k96_0 = true := by decide +kernel
theorem single96_0 : fast roots z96.1 z96.2 d96_0 k96_0 1 = true := by decide +kernel
def q96_0 := quick z96.1 z96.2 d96_0 k96_0 2
theorem step96_0_0 : (pairRows.take 40).all q96_0 = true := by decide +kernel
theorem step96_0_1 : ((pairRows.drop 40).take 40).all q96_0 = true := by decide +kernel
theorem step96_0_2 : (((pairRows.drop 40).drop 40).take 40).all q96_0 = true := by decide +kernel
theorem step96_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q96_0 = true := by decide +kernel
theorem double96_0 : fast roots z96.1 z96.2 d96_0 k96_0 2 = true := by
  change pairRows.all q96_0 = true
  apply joinRows 40 step96_0_0
  apply joinRows 40 step96_0_1
  apply joinRows 40 step96_0_2
  exact step96_0_3
theorem checked96_0 : check roots z96.1 z96.2 d96_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table96_0 single96_0 double96_0
theorem pass96 : certify roots z96.1 z96.2 d96_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked96_0,Bool.and_self]
  · decide +kernel
theorem ready96 : ready (base roots) (OddTwo.Small.colour z96.1) z96.2 := word lab tri pass96
def z97 : ℕ × Shade := ((recBits% 11 0x1c8590690d2090704202b824268290420640a810a11412804488810920e2885009a132260420610a4120230440640c41582602a0500700d), 5)
def d97_0 : Data := ⟨![[(7, 2), (8, 4), (1, 3), (6, 1), (3, 7)], [(5, 2), (7, 3), (0, 0), (4, 8), (6, 6)], [(6, 0), (5, 6), (7, 1), (4, 3), (2, 2)], [(5, 3), (8, 7), (2, 0), (1, 4), (3, 1)]], ![[[66], [9, 66]], [[48], [65]], [[48], [48, 132], [48, 260]], [[258], [260], [33, 258]]]⟩
def k97_0 : Cache := ![(recBits% 11 0xda4b4768ad0518a2d4528750da1542684507556aa954a9852ea594aa8e51aa2d4428750c648c89902b0558aa95429c52ca494728c5147a0f31e43c4780cb194324640a914e2985287b0f41e4340670cc1902f05b0b41642c0570ac1541f83e07a0f01a8330640c01782d03a0700d0190260480800f),(recBits% 11 0xda4b456868c517a2d4568a50ea1b42e85509a11419562ab550a614b29451ca354628a512a2142992322640ab9562aa550a694c296518a28f41e2330658ca1922a4540a60f81e83c8680cc1943205e0b816c2d0590ac1541f83e07a0f01b0340660c81883005c0b40e81c0320480800f),(recBits% 11 0x1b4968ed15a0a2f4568a50ea1b43285d08a0f41a82aac556aa54ba95528a3946a8b514a254428650a650c91912ae558aa94d29852ca494828e5187a0f219832c650c81522a05287a0f21e0330650c81782d85a0b215c2b05507e0f81e03606a0d0198320620c01782e05a06c0d0190260480880f),(recBits% 11 0x3692d1da2a2f4528750aa1342283d05556aa55429852ea554a28e518a2d45289510a1d42994326648c81582ae554aa14e29852ca514929051ca31451e83cc788cb194324540a714c1ec3d0790f01a0328640b816c2d0590b015c2b05507e0f41e0340660c81782e05a0740e01a0260440800f)]
theorem table97_0 : correct roots z97.1 d97_0 k97_0 = true := by decide +kernel
theorem single97_0 : fast roots z97.1 z97.2 d97_0 k97_0 1 = true := by decide +kernel
def q97_0 := quick z97.1 z97.2 d97_0 k97_0 2
theorem step97_0_0 : (pairRows.take 40).all q97_0 = true := by decide +kernel
theorem step97_0_1 : ((pairRows.drop 40).take 40).all q97_0 = true := by decide +kernel
theorem step97_0_2 : (((pairRows.drop 40).drop 40).take 40).all q97_0 = true := by decide +kernel
theorem step97_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q97_0 = true := by decide +kernel
theorem double97_0 : fast roots z97.1 z97.2 d97_0 k97_0 2 = true := by
  change pairRows.all q97_0 = true
  apply joinRows 40 step97_0_0
  apply joinRows 40 step97_0_1
  apply joinRows 40 step97_0_2
  exact step97_0_3
theorem checked97_0 : check roots z97.1 z97.2 d97_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table97_0 single97_0 double97_0
theorem pass97 : certify roots z97.1 z97.2 d97_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked97_0,Bool.and_self]
  · decide +kernel
theorem ready97 : ready (base roots) (OddTwo.Small.colour z97.1) z97.2 := word lab tri pass97
def z98 : ℕ × Shade := ((recBits% 11 0x69152190104e04c0680b011c0a224408450820a41281ca1112220428849081862845009a10c210310610c01402504808a1101882b04c0580a80c), 5)
def d98_0 : Data := ⟨![[(3, 0), (5, 6), (6, 8), (7, 1), (2, 7)], [(1, 0), (4, 6), (6, 3), (3, 1), (8, 4)], [(5, 7), (8, 3), (0, 2), (7, 4), (2, 0)], [(6, 1), (4, 2), (5, 0), (1, 3), (7, 7)]], ![[], [[80], [3, 80], [10, 80]], [[132], [257], [132, 257]], [[66], [48, 66]]]⟩
def k98_0 : Cache := ![(recBits% 11 0x3692d15a0a2f4568a50ea1b43285d0aa1141e83505558aa954a9652aa514728c514a254328532864cc89902ae554aa14d296528a494828c3d0798f019832c650a915029c5287b0f41e4330650c81782e85c0b61682c8580ae1582a83f07c0f41b0350660c41802f05c0700d8190260440800f),(recBits% 11 0x368ad0da0a2f45a8ad14a1b43285d08a0f41a82aac554aa55429852ea554a28e51aa3144a8850ea1942993320560ab9552a8538a694b292520a30f41e63c8780cc192320548a814e2985287c0f41e0340660c81782e85c0b21602a84007c0f41e0360680cc1782e05a0740e01b03204c08810),(recBits% 11 0x3692d1da2a2f45a8a50ea1b42a84d08558aa954aa852ca514728c516a2944a8650a650c919132055cab1552a8538a694c296520a31451e83cc790f119832c650a91502983e07b0f41e4338660ca1902f05d0b816c2d0590b01541f83d0780d81a8340660c81882e05a0700d0190260480800f),(recBits% 11 0x1b4968ed0d18a2f45a8ad14a1d43285508a0f41a82aab554aa55429652aa514628b514a2143a8650a650c99922b055cab15529852ca494828c3d0798f0198324640a91502985287b0f41e0340670cc1782e05a0b215c2a84007e0f81e0360680cc190310600bc1702d03a0700d81a03204c08810)]
theorem table98_0 : correct roots z98.1 d98_0 k98_0 = true := by decide +kernel
theorem single98_0 : fast roots z98.1 z98.2 d98_0 k98_0 1 = true := by decide +kernel
def q98_0 := quick z98.1 z98.2 d98_0 k98_0 2
theorem step98_0_0 : (pairRows.take 40).all q98_0 = true := by decide +kernel
theorem step98_0_1 : ((pairRows.drop 40).take 40).all q98_0 = true := by decide +kernel
theorem step98_0_2 : (((pairRows.drop 40).drop 40).take 40).all q98_0 = true := by decide +kernel
theorem step98_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q98_0 = true := by decide +kernel
theorem double98_0 : fast roots z98.1 z98.2 d98_0 k98_0 2 = true := by
  change pairRows.all q98_0 = true
  apply joinRows 40 step98_0_0
  apply joinRows 40 step98_0_1
  apply joinRows 40 step98_0_2
  exact step98_0_3
theorem checked98_0 : check roots z98.1 z98.2 d98_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table98_0 single98_0 double98_0
theorem pass98 : certify roots z98.1 z98.2 d98_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked98_0,Bool.and_self]
  · decide +kernel
theorem ready98 : ready (base roots) (OddTwo.Small.colour z98.1) z98.2 := word lab tri pass98
def z99 : ℕ × Shade := ((recBits% 11 0x1a4548641c1181502604406704e05c022144084908a09408504899081823005089a10c210300520a012c230450540a01381602a0500680c), 2)
def d99_0 : Data := ⟨![[(5, 6), (8, 1), (7, 4), (2, 3), (6, 5)], [(3, 4), (1, 6), (8, 3), (5, 0), (2, 1)], [(6, 4), (1, 0), (4, 7), (7, 5), (5, 1)], [(7, 8), (8, 5), (4, 4), (3, 7), (6, 3)]], ![[[132], [66, 132]], [[12], [3, 12], [12, 258]], [[66], [20, 66]], [[136], [20, 136], [136, 257]]]⟩
def k99_0 : Cache := ![(recBits% 11 0x6d25a3b454628b514a1d4368650aa1342282aac552aa14c29551ca3545a8a512a2142993324644c81562aa550a694c294520a394628a3d0790f119832c650c915029c5307c0f61e83c0660ca1902f05d0b816c2d0590b015c2b04007c0f41e0350680cc190310600bc1702d03a06c0d0190260440800f),(recBits% 11 0x3692d0da0a2f4568a50ea1b42a84d08a0cab155aa952ea594a28e51aa314528850ea1942994326648c89902ae558aa95429a530a514928e518a28f41e23c0660ca1922a4538a614a1ec3d0790ce198328640bc1742e05a0b21602b85507c0f41b0350680c41802f05c0700d81a03204c0900f),(recBits% 11 0xda3b45686d0518a2f45a8ad14a1d43685509a1141e832ac554aa55429852ca554a28e518a2943a8650a650c99912b055cab15529a530a494828e3cc788f0196328648c814e2985287b0f21e0340650c81782e85a0b21602b0550800fc1f03c06c0d0190310600bc1702d03a0700d0190260480880f),(recBits% 11 0x3692d1da2a3145e8b514a1d43285509a11415552a9530a5d4b29551ca354628b512a2143a86326644c81572ac554a694c296528a414728c514798f11e0330650c91902a4540a714a1f03c8780d019c3205e0ba16c2c8580ac1542003e07a0f01b0340640c41782e03a06c0d0190240440800f)]
theorem table99_0 : correct roots z99.1 d99_0 k99_0 = true := by decide +kernel
theorem single99_0 : fast roots z99.1 z99.2 d99_0 k99_0 1 = true := by decide +kernel
def q99_0 := quick z99.1 z99.2 d99_0 k99_0 2
theorem step99_0_0 : (pairRows.take 40).all q99_0 = true := by decide +kernel
theorem step99_0_1 : ((pairRows.drop 40).take 40).all q99_0 = true := by decide +kernel
theorem step99_0_2 : (((pairRows.drop 40).drop 40).take 40).all q99_0 = true := by decide +kernel
theorem step99_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q99_0 = true := by decide +kernel
theorem double99_0 : fast roots z99.1 z99.2 d99_0 k99_0 2 = true := by
  change pairRows.all q99_0 = true
  apply joinRows 40 step99_0_0
  apply joinRows 40 step99_0_1
  apply joinRows 40 step99_0_2
  exact step99_0_3
theorem checked99_0 : check roots z99.1 z99.2 d99_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table99_0 single99_0 double99_0
theorem pass99 : certify roots z99.1 z99.2 d99_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked99_0,Bool.and_self]
  · decide +kernel
theorem ready99 : ready (base roots) (OddTwo.Small.colour z99.1) z99.2 := word lab tri pass99
def batch : Palette := [z96, z97, z98, z99]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready96
  · exact ready97
  · exact ready98
  · exact ready99
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B96

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B100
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

def z100 : ℕ × Shade := ((recBits% 11 0xe42c8390291c8182504604c08808e09c0a20422815021422804488490620a410608c01442804c0860a6128228310600a81482804c0940700c), 2)
def d100_0 : Data := ⟨![[(3, 4), (8, 0), (4, 6), (6, 1), (1, 8)], [(7, 4), (5, 8), (8, 5), (6, 3), (1, 6)], [(2, 7), (7, 5), (8, 4), (0, 8), (5, 0)], [(4, 1), (5, 7), (6, 0), (2, 5), (7, 8)]], ![[[18], [24], [18, 257]], [[258], [33, 258]], [[5], [33]], [[20], [80], [20, 65]]]⟩
def k100_0 : Cache := ![(recBits% 11 0x3692d1da2b414628bd14a1b43285509a0f415562aa552a614ba9652aa5146a8c514a254428750ca14ca191320560ab15529852ca514928e518a28f41e63c4780cc196328648a915029c5307c0f619c328640ba16c2c8580ac1542003f07c0f41a8340660c41802e03a0700d8190240440800f),(recBits% 11 0xda4b476828bd15a2942e85509a1141a82aac556aa954a9852ea594aa8d518a2d44a8750c650c89902b0558aa94c296528a494728c5147a0f21e0330658c81522a05387c0f61e83c8780d019c330640ba1702d8590b015c2b0550800f81e83c06a0d0198320600bc1702d03a0700d81a0320480800f),(recBits% 11 0x6d1da1b414628bd15a1d43685d0aa1341a82aac556aa95429852ea5946a8c514a2543a8532864cc91902b055caa94e29a530a594a29251ca30f31e43c4780cb194320530a50f61e83c8780d01983285e0ba16c2d0590ae1582a84007e0f81e83606a0d01983105e0b81681b03404c0880f),(recBits% 11 0xda4b4768ad0518a2d4568a50ea1b43285d0aa1342283d06556aa954a9652aa5146a8b514a2143a8650a650c89582aa550a714d296528a494828a3d0798f2198328640a915029c5287c0f61e4330650bc1742e05b0b21602b8560800f81e83c06c0d41a0320620c01782e05a0740d0190260440800f)]
theorem table100_0 : correct roots z100.1 d100_0 k100_0 = true := by decide +kernel
theorem single100_0 : fast roots z100.1 z100.2 d100_0 k100_0 1 = true := by decide +kernel
def q100_0 := quick z100.1 z100.2 d100_0 k100_0 2
theorem step100_0_0 : (pairRows.take 40).all q100_0 = true := by decide +kernel
theorem step100_0_1 : ((pairRows.drop 40).take 40).all q100_0 = true := by decide +kernel
theorem step100_0_2 : (((pairRows.drop 40).drop 40).take 40).all q100_0 = true := by decide +kernel
theorem step100_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q100_0 = true := by decide +kernel
theorem double100_0 : fast roots z100.1 z100.2 d100_0 k100_0 2 = true := by
  change pairRows.all q100_0 = true
  apply joinRows 40 step100_0_0
  apply joinRows 40 step100_0_1
  apply joinRows 40 step100_0_2
  exact step100_0_3
theorem checked100_0 : check roots z100.1 z100.2 d100_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table100_0 single100_0 double100_0
theorem pass100 : certify roots z100.1 z100.2 d100_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked100_0,Bool.and_self]
  · decide +kernel
theorem ready100 : ready (base roots) (OddTwo.Small.colour z100.1) z100.2 := word lab tri pass100
def z101 : ℕ × Shade := ((recBits% 11 0x390b20521a4104a0440680ae011122144084d052092844488890b20a308608c0146264430840c4184280470540a01301602a0500680c), 0)
def d101_0 : Data := ⟨![[(2, 3), (8, 7), (3, 2), (5, 6), (1, 4)], [(7, 2), (0, 1), (4, 3), (6, 7), (8, 8)], [(5, 3), (1, 7), (7, 4), (2, 5), (4, 2)], [(5, 4), (7, 3), (3, 1), (6, 5), (8, 2)]], ![[[260], [24, 260], [40, 260]], [[17], [65], [17, 136]], [[48], [48, 132], [48, 260]], []]⟩
def k101_0 : Cache := ![(recBits% 11 0x6d25a2b4145e8b50da1942a84d07a0aab155aa8530a5d4b295518a2d45289510a1d43285326648c89902b0558aa94d29852ca5149290518a28f41e43c0660c91902a4538a614a1f03c8780d019c330650ba1702d85a0b21602b8560aa1001f83d06a0cc1903005c0b40e81c03604808810),(recBits% 11 0x368ed15a1b4145e8b515a294368650aa1141e82aac554aa54ba9652aa3946a8c516a2544287328644c81582ac554aa14c296528a49471e83c4780cb194324640a915029c5287c0f61e43c0680ce1902f05d0b61682c0550800fc1f03d0780d81a8340660c81883005e0b40e81b03204c0900f),(recBits% 11 0x1b4968ed15a1a314568a50ea1b43285509a1141e83505558aad5429852aa514728d514a254428650a64cc89902b0558aa95429c534a614a29051ca31451e63c8660cb194324548a714c1ec3d0790f0198328640ba1702d0580ae1582a84007c0f41e0360680c81883005c0b40e81b03204c09011),(recBits% 11 0xda3b456868bd16a2b43685d0aa1141e83505558aad5429852ea594a28e51aa3145289510a1d42994324644ac1562aa550a714c296528a394628a3d0798f21e2330658c915229c5307c0f61e43c0680ce1943205e0ba1702d85a0b21602b8560aa1001f83d0780d8198320620c01701d03806c0d0190260480880f)]
theorem table101_0 : correct roots z101.1 d101_0 k101_0 = true := by decide +kernel
theorem single101_0 : fast roots z101.1 z101.2 d101_0 k101_0 1 = true := by decide +kernel
def q101_0 := quick z101.1 z101.2 d101_0 k101_0 2
theorem step101_0_0 : (pairRows.take 40).all q101_0 = true := by decide +kernel
theorem step101_0_1 : ((pairRows.drop 40).take 40).all q101_0 = true := by decide +kernel
theorem step101_0_2 : (((pairRows.drop 40).drop 40).take 40).all q101_0 = true := by decide +kernel
theorem step101_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q101_0 = true := by decide +kernel
theorem double101_0 : fast roots z101.1 z101.2 d101_0 k101_0 2 = true := by
  change pairRows.all q101_0 = true
  apply joinRows 40 step101_0_0
  apply joinRows 40 step101_0_1
  apply joinRows 40 step101_0_2
  exact step101_0_3
theorem checked101_0 : check roots z101.1 z101.2 d101_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table101_0 single101_0 double101_0
theorem pass101 : certify roots z101.1 z101.2 d101_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked101_0,Bool.and_self]
  · decide +kernel
theorem ready101 : ready (base roots) (OddTwo.Small.colour z101.1) z101.2 := word lab tri pass101
def z102 : ℕ × Shade := ((recBits% 11 0x39024141181502604405808e0d10a124228410520640a50889110212410610c11802885009a132214310610a2140258320520a01302504805c0700c), 2)
def d102_0 : Data := ⟨![[(1, 1), (3, 8), (6, 6), (2, 0), (7, 5)], [(7, 3), (6, 7), (3, 1), (5, 0), (8, 5)], [(8, 6), (5, 3), (1, 0), (0, 4), (2, 1)], [(4, 5), (5, 1), (8, 8), (7, 0), (6, 3)]], ![[[68], [10, 68], [18, 68]], [[40], [40, 132]], [[257], [288]], []]⟩
def k102_0 : Cache := ![(recBits% 11 0xda4b4768ad0da0a3145a8ad14a1d4368650ba1342283d06a0aaad552a852ca554a28d518a2d4428650a650c9991320554aa14e29a52ca494828c3d0798f21e23c0658ca1902a4540a714c2943e07b0f01a0330650c81782e85c0b215c2b0550800f81e03606a0d01883005e0b40e81b03204808810),(recBits% 11 0x6d15a1b4145e8b515a294368650aa1141e832ac556aa54c29752ca3946a8c516a254428750c650c999232055cab15429c534a614a292520a28f41e43c0648c815229c530a50f81ec3c8780d019c330650bc1742e05b0b41642b8560aa1001f83d0780d81a8330620c01681d03806c0d0190240440800f),(recBits% 11 0xda4b4545e8b515a1d43685d09a0eab155aaa552aa14ba9652aa514728b514a2543a86328648c89902ae558aa95429c534a594a28e518a28f41e63c8780cc196328640a914e2943e07b0f41e4338660c81782e85b0b41642b05507c0f41e03606a0c81882f05c0b40d81a03204c0800f),(recBits% 11 0x1b4968ed0518a2f4568a50ea1b42e85508a0d415562aa552aa14c29652aa514728c516a2944a8750ca14c999232255cab15529a530a594a29051ca28f41e63c8660cb1942a4540a714a1f03d87a0f219c330650bc1742d8590ae1582003f07c0f41e0350680cc190310600bc1702d03a0700d01902604808810)]
theorem table102_0 : correct roots z102.1 d102_0 k102_0 = true := by decide +kernel
theorem single102_0 : fast roots z102.1 z102.2 d102_0 k102_0 1 = true := by decide +kernel
def q102_0 := quick z102.1 z102.2 d102_0 k102_0 2
theorem step102_0_0 : (pairRows.take 40).all q102_0 = true := by decide +kernel
theorem step102_0_1 : ((pairRows.drop 40).take 40).all q102_0 = true := by decide +kernel
theorem step102_0_2 : (((pairRows.drop 40).drop 40).take 40).all q102_0 = true := by decide +kernel
theorem step102_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q102_0 = true := by decide +kernel
theorem double102_0 : fast roots z102.1 z102.2 d102_0 k102_0 2 = true := by
  change pairRows.all q102_0 = true
  apply joinRows 40 step102_0_0
  apply joinRows 40 step102_0_1
  apply joinRows 40 step102_0_2
  exact step102_0_3
theorem checked102_0 : check roots z102.1 z102.2 d102_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table102_0 single102_0 double102_0
theorem pass102 : certify roots z102.1 z102.2 d102_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked102_0,Bool.and_self]
  · decide +kernel
theorem ready102 : ready (base roots) (OddTwo.Small.colour z102.1) z102.2 := word lab tri pass102
def z103 : ℕ × Shade := ((recBits% 11 0x691521a4120608c1081101a02b824428410520940a810a1911212420831041802885089a13021c308600a4144250490901141982a0480580a814), 1)
def d103_0 : Data := ⟨![[(7, 5), (5, 3), (3, 0), (2, 4), (6, 6)], [(1, 2), (4, 4), (7, 8), (5, 0), (8, 5)], [(7, 7), (8, 8), (0, 4), (2, 0), (3, 5)], [(5, 7), (4, 5), (8, 4), (1, 8), (6, 0)]], ![[[40]], [[288], [80, 288]], [[5], [12], [12, 129]], [[18], [80], [80, 288]]]⟩
def k103_0 : Cache := ![(recBits% 11 0xda4b4768ad0518a2d4528750da1942e85508a0f41a82aac556aa54c29652aa354628b512a2143993324644c81562aa550a694c294520a39461e83cc790f0196320548a814e2943e07b0f0198328640bc1742e05b0b41642c0570ac1542003d0780d8198320620c01702d03a06c0d0190260480800f),(recBits% 11 0x6d15a1a2f45a8ad14a1b43285d08a0f41a82aac556aa54c29752aa514728d516a254428650a650c99902b055cab15529c534a614b29051ca31451e83c8780cc194324640a914c2943e07b0f41e0340670cc1902f05d0b81642c0570800fc1e83c06c0d41a0310600bc1702d03a0700d81a03204c08810),(recBits% 11 0x1b4968ed15a0a3145a8a50ea1b43285509a1141555aaa552a614b29551ca354628b512a2143194326648c81582ac554aa14e29a530a594a290518a28f41e63c8788f0196328648c81522a05287b0f41e43c0680cc1943205e0ba1702d8590b01582a83e0780d4198320600b81681d03404c0800f),(recBits% 11 0x1b4968ed0d18a2f4568a50ea1742a84d08a0d415562ab554aa55429852ea594aa9451ca3145a8a512a2143a8650a648c81572ac554aa14c296528a414728a3d0798f219832c650c915229c5307c0f61e83c0680ce1983205e0b81642c0570aa1001f03d0780d8198320620c01782e05a0740e01b0340440800f)]
theorem table103_0 : correct roots z103.1 d103_0 k103_0 = true := by decide +kernel
theorem single103_0 : fast roots z103.1 z103.2 d103_0 k103_0 1 = true := by decide +kernel
def q103_0 := quick z103.1 z103.2 d103_0 k103_0 2
theorem step103_0_0 : (pairRows.take 40).all q103_0 = true := by decide +kernel
theorem step103_0_1 : ((pairRows.drop 40).take 40).all q103_0 = true := by decide +kernel
theorem step103_0_2 : (((pairRows.drop 40).drop 40).take 40).all q103_0 = true := by decide +kernel
theorem step103_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q103_0 = true := by decide +kernel
theorem double103_0 : fast roots z103.1 z103.2 d103_0 k103_0 2 = true := by
  change pairRows.all q103_0 = true
  apply joinRows 40 step103_0_0
  apply joinRows 40 step103_0_1
  apply joinRows 40 step103_0_2
  exact step103_0_3
theorem checked103_0 : check roots z103.1 z103.2 d103_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table103_0 single103_0 double103_0
theorem pass103 : certify roots z103.1 z103.2 d103_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked103_0,Bool.and_self]
  · decide +kernel
theorem ready103 : ready (base roots) (OddTwo.Small.colour z103.1) z103.2 := word lab tri pass103
def batch : Palette := [z100, z101, z102, z103]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready100
  · exact ready101
  · exact ready102
  · exact ready103
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B100

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B104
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

def z104 : ℕ × Shade := ((recBits% 11 0x721641a4704a08c10815016023804448450520941081902142280448831051842844d09810c214420620c2180288500900c8188290500900b80d), 4)
def d104_0 : Data := ⟨![[(3, 5), (5, 8), (7, 3), (6, 2), (2, 0)], [(6, 3), (1, 6), (3, 0), (7, 8), (8, 1)], [(8, 2), (4, 8), (5, 3), (7, 0), (6, 7)], [(1, 8), (4, 2), (2, 1), (8, 5), (5, 6)]], ![[[40], [132], [20, 40]], [[10], [66]], [[288], [24, 288], [80, 288]], [[18], [18, 288]]]⟩
def k104_0 : Cache := ![(recBits% 11 0x1b4768ad0517a2d4568a50ea1b43285d0aa1342283505558aad54a95528a3946a8b514a2544286328648c89562aa550a614b294524a394628a3d0798f21e0330650a915029c5287c0f61e83c8670ca1902f05d0b816c2d0580ae1582a83f07c0f41b0350660c41802f05c0700d8190260440800f),(recBits% 11 0xda3b436828bd16a2b45286d0ca1542283d06558aa55429852ca554a28e518a2944a8750ca14ca193324644ac1572ac554a714d292520a38f41e63c8788f019832c648c81522a0538a614a1f03d8790f01a0338660ca1742e05a0b21602b0550800fc1e03606a0c01702d03a06c0d0190260480880f),(recBits% 11 0x1b496868bd16a2b43a86d0ca1742684506558aa954aa8530a594aa8c516a2944a8750ca14c999232055cab1552a8530a594a29051ca31451e83cc780cc196324540a614a1ec3d0780d019c3205e0ba1702d0590ae1542003f07c0f41e03606a0cc190310600bc1702d03a0700d81902604808810),(recBits% 11 0x1b45686d0518a2b4528750ca1742683d06a0aab155aaa552aa14c297528a3946a8c516a2543a8650a650c91902b055caa95429c534a614b29051ca31451e63c8780cb194320540a714c2943e07b0f41e0340670c81782e8590b015c2a83f07a0f01b0350680cc1883005c0b40e81c03404c09011)]
theorem table104_0 : correct roots z104.1 d104_0 k104_0 = true := by decide +kernel
theorem single104_0 : fast roots z104.1 z104.2 d104_0 k104_0 1 = true := by decide +kernel
def q104_0 := quick z104.1 z104.2 d104_0 k104_0 2
theorem step104_0_0 : (pairRows.take 40).all q104_0 = true := by decide +kernel
theorem step104_0_1 : ((pairRows.drop 40).take 40).all q104_0 = true := by decide +kernel
theorem step104_0_2 : (((pairRows.drop 40).drop 40).take 40).all q104_0 = true := by decide +kernel
theorem step104_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q104_0 = true := by decide +kernel
theorem double104_0 : fast roots z104.1 z104.2 d104_0 k104_0 2 = true := by
  change pairRows.all q104_0 = true
  apply joinRows 40 step104_0_0
  apply joinRows 40 step104_0_1
  apply joinRows 40 step104_0_2
  exact step104_0_3
theorem checked104_0 : check roots z104.1 z104.2 d104_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table104_0 single104_0 double104_0
theorem pass104 : certify roots z104.1 z104.2 d104_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked104_0,Bool.and_self]
  · decide +kernel
theorem ready104 : ready (base roots) (OddTwo.Small.colour z104.1) z104.2 := word lab tri pass104
def z105 : ℕ × Shade := ((recBits% 11 0xe42a454869041182102603b804428810921142081902141226428841061823005189a13221431060096118228310500500680c), 0)
def d105_0 : Data := ⟨![[(2, 5), (5, 4), (6, 3), (8, 6), (4, 7)], [(8, 1), (0, 7), (6, 6), (7, 8), (3, 4)], [(7, 6), (1, 7), (2, 4), (4, 1), (5, 5)], [(8, 5), (1, 4), (3, 6), (5, 7), (7, 2)]], ![[[48], [260]], [[65], [257]], [[132], [24, 132], [48, 132]], [[258], [40, 258]]]⟩
def k105_0 : Cache := ![(recBits% 11 0x6d25a2b414628ad0ea1942e85509a0f41a82aac556aa55429752ca554728d518a2d45289510a1d43193322640ac1572aa538a694b292520a28f31e0330658ca1902a4540a714a1ec3d0790ce1983285d0b816c2d0570ac1542003f07c0f41b0350680cc190310600bc1702d03a0700d81a0260480800f),(recBits% 11 0xda4b4768ad0d18a2f45a8ad0ea1b43285d09a0eaa954aa8530a594a28e518a2d4528950ea14ca193322640ac1552a8538a694b294520a28f41e63c8788f0194324640a915029c5287b0f41e43c0680ce198328640bc1702d85a0b21602a83f07c0f41e0350680cc1802f05a0740e01b0260480880f),(recBits% 11 0x6d1da2b436828c517a2b4528750da1942a84d08a0f41a82aac556aa954a9852ea3946a8c510a1d43194324644c81582ae554aa14d298528a494828c514790f11e032c650c91902a0538a614a1e83c8780d01943205e0b81682c8570ac1001f83d0780d81a0320620c01782e05a0740d0190260480880f),(recBits% 11 0x6d25a2b434628bd16a2b43686509a1141e832ab552aa14b295528a354628a510a1d43193324644c81582ae558aa95429c534a614929051ca28f41e43c4780cc192320538a614a1f03d8790d019c330650c81782e85c0b41642c0560aa0fc1e83c06c0d4190310600b81681d03806c0d0190260480880f)]
theorem table105_0 : correct roots z105.1 d105_0 k105_0 = true := by decide +kernel
theorem single105_0 : fast roots z105.1 z105.2 d105_0 k105_0 1 = true := by decide +kernel
def q105_0 := quick z105.1 z105.2 d105_0 k105_0 2
theorem step105_0_0 : (pairRows.take 40).all q105_0 = true := by decide +kernel
theorem step105_0_1 : ((pairRows.drop 40).take 40).all q105_0 = true := by decide +kernel
theorem step105_0_2 : (((pairRows.drop 40).drop 40).take 40).all q105_0 = true := by decide +kernel
theorem step105_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q105_0 = true := by decide +kernel
theorem double105_0 : fast roots z105.1 z105.2 d105_0 k105_0 2 = true := by
  change pairRows.all q105_0 = true
  apply joinRows 40 step105_0_0
  apply joinRows 40 step105_0_1
  apply joinRows 40 step105_0_2
  exact step105_0_3
theorem checked105_0 : check roots z105.1 z105.2 d105_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table105_0 single105_0 double105_0
theorem pass105 : certify roots z105.1 z105.2 d105_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked105_0,Bool.and_self]
  · decide +kernel
theorem ready105 : ready (base roots) (OddTwo.Small.colour z105.1) z105.2 := word lab tri pass105
def z106 : ℕ × Shade := ((recBits% 11 0xe40a4548208c108150260440670684904a0840c810a094022041882904184304600a11402684c8850c4144250480640c41802904c0940b80c), 0)
def d106_0 : Data := ⟨![[(0, 3), (7, 2), (6, 6), (3, 8), (5, 1)], [(2, 5), (6, 2), (5, 4), (8, 6), (1, 8)], [(1, 4), (5, 5), (4, 8), (8, 2), (7, 6)], [(3, 1), (7, 7), (8, 8), (4, 6), (6, 4)]], ![[[9], [33], [40]], [], [[18]], [[24], [24, 258]]]⟩
def k106_0 : Cache := ![(recBits% 11 0x368ed15a1b414628bd16a2b43a86d0ca1742a84d08a0f419562aa550a614ba96528a3946a8c512a2143994326644ab9552a8538a694b294524a41461e63c8788f0194324540a70f81e83c8780d019c330640bc1742e05b0b41642c0570ac1001f03d0780d81a0320620b80e81b03404808810),(recBits% 11 0x6d25a1b414628b515a1942e85509a0d415562ab554aa55429852ea5546a8c516a2944a8850ea18ca193324640ac1572ac534a614a292520a39451e83cc788f019832c648c81522a05287c0f61e43c0680ce1982e85c0b61642c0570ac1542003f07c0f41a8340640c41782e05a0700d81a0240440800f),(recBits% 11 0x6d25a2b414628b515a2943a8650ba1341e832ab554aa55429752ca5546a8c516a2143a8532864cc89902b055cab1552a8538a694c296524a414728c5147a0f31e0330658ca1902a4538a50f81ec3c8680ca1902f05d0b21602b0550800fc1f03d0780d81a0330600bc1702d03a0700d01902604808810),(recBits% 11 0xda4b47686d0518a2f4568a50ea1b42a84506a0aab155aaa52ea594a28e51aa3145289510a1d42992322640ab9562aa534a614b294520a39451e83c8780cc196328648a915029c530a50f41e4340660ca1902f05c0b61682c8570ac1542003f07c0d81a8340660c41782e03a0700d01902604808810)]
theorem table106_0 : correct roots z106.1 d106_0 k106_0 = true := by decide +kernel
theorem single106_0 : fast roots z106.1 z106.2 d106_0 k106_0 1 = true := by decide +kernel
def q106_0 := quick z106.1 z106.2 d106_0 k106_0 2
theorem step106_0_0 : (pairRows.take 40).all q106_0 = true := by decide +kernel
theorem step106_0_1 : ((pairRows.drop 40).take 40).all q106_0 = true := by decide +kernel
theorem step106_0_2 : (((pairRows.drop 40).drop 40).take 40).all q106_0 = true := by decide +kernel
theorem step106_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q106_0 = true := by decide +kernel
theorem double106_0 : fast roots z106.1 z106.2 d106_0 k106_0 2 = true := by
  change pairRows.all q106_0 = true
  apply joinRows 40 step106_0_0
  apply joinRows 40 step106_0_1
  apply joinRows 40 step106_0_2
  exact step106_0_3
theorem checked106_0 : check roots z106.1 z106.2 d106_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table106_0 single106_0 double106_0
theorem pass106 : certify roots z106.1 z106.2 d106_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked106_0,Bool.and_self]
  · decide +kernel
theorem ready106 : ready (base roots) (OddTwo.Small.colour z106.1) z106.2 := word lab tri pass106
def z107 : ℕ × Shade := ((recBits% 11 0x721641a4120a40c8082304202b8270088d0920940a810a11412804448490820e3044d8860c2180250460880c8188300540a0130250280380680c), 2)
def d107_0 : Data := ⟨![[(5, 3), (8, 4), (0, 0), (6, 6), (7, 1)], [(6, 0), (5, 1), (2, 5), (7, 7), (1, 6)], [(8, 5), (6, 4), (1, 1), (4, 8), (2, 6)], [(7, 0), (4, 1), (5, 6), (3, 4), (8, 8)]], ![[[33], [129]], [], [[18], [18, 260]], [[40], [136]]]⟩
def k107_0 : Cache := ![(recBits% 11 0x1b4968ed1518a2f45a8750da1542684505556aa954aa852ea594a28d518a2d4528850c650c9191320560ab1552a8538a614b292518a28f41e63c8788cc196324548a80f81ec3d0790d019c328640bc1742e05a0b21602b0550800fc1f03d0780d81a8340660c81882e05a0700d0190260480800f),(recBits% 11 0xda4b456828c517a2b45286d0ca1742684507a0d415562aa552aa14c295528a3145a8a512a1d43285328648c89582ae554a694c296524a414728c3d0798f21e0330658ca1522a0538a50f81ec3d0790f01a0338650ba1702d85a0b21602b0550800f41e0350660c81802f05c0b40e81c0320440800f),(recBits% 11 0xda4b4768ad0d17a2d4568750da1742684507a0cab1552a9550a5d4b29451ca3545a8a512a2143a8650a650c91902ae558aa14e29a528a494728a3d0790f11e0330658ca192320548a814e2943e07a0f21e0330650c81782d0590ae1581f83e07a0f01b0350660c01782e05a0700d0190260480800f),(recBits% 11 0x6d1da1b4145e8b515a294368650ba1141e83505554aa54c29652aa3946a8c516a254428750c650c9992320560ab9562aa550a714d29852ca514828e518a28f41e63c0660c91522985287c0f41e0340670cc1782e05a0b21602b8550800f81e83c06c0d0198320620b81681d03806c0c8130240440800f)]
theorem table107_0 : correct roots z107.1 d107_0 k107_0 = true := by decide +kernel
theorem single107_0 : fast roots z107.1 z107.2 d107_0 k107_0 1 = true := by decide +kernel
def q107_0 := quick z107.1 z107.2 d107_0 k107_0 2
theorem step107_0_0 : (pairRows.take 40).all q107_0 = true := by decide +kernel
theorem step107_0_1 : ((pairRows.drop 40).take 40).all q107_0 = true := by decide +kernel
theorem step107_0_2 : (((pairRows.drop 40).drop 40).take 40).all q107_0 = true := by decide +kernel
theorem step107_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q107_0 = true := by decide +kernel
theorem double107_0 : fast roots z107.1 z107.2 d107_0 k107_0 2 = true := by
  change pairRows.all q107_0 = true
  apply joinRows 40 step107_0_0
  apply joinRows 40 step107_0_1
  apply joinRows 40 step107_0_2
  exact step107_0_3
theorem checked107_0 : check roots z107.1 z107.2 d107_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table107_0 single107_0 double107_0
theorem pass107 : certify roots z107.1 z107.2 d107_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked107_0,Bool.and_self]
  · decide +kernel
theorem ready107 : ready (base roots) (OddTwo.Small.colour z107.1) z107.2 := word lab tri pass107
def batch : Palette := [z104, z105, z106, z107]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready104
  · exact ready105
  · exact ready106
  · exact ready107
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B104

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B108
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

def z108 : ℕ × Shade := ((recBits% 11 0xe40a4320a0941182101d1122042482d0320540850c8810a21242082904184304600a21422644c0861081482884a0901181982a0480540700d), 4)
def d108_0 : Data := ⟨![[(3, 7), (8, 6), (4, 2), (7, 3), (0, 0)], [(1, 1), (3, 3), (6, 5), (7, 2), (5, 8)], [(7, 6), (8, 3), (2, 5), (5, 1), (1, 2)], [(8, 5), (4, 3), (5, 2), (2, 0), (6, 6)]], ![[[24], [129], [20, 129]], [[130], [136], [65, 130]], [], [[20], [20, 33]]]⟩
def k108_0 : Cache := ![(recBits% 11 0xda4b4768ad0518a2f45a86d0ca1542283d05558aa954a9852ca554a28e518a2d4528750c650c9991320560ab9562aa550a714d29852ca394628a3d0798f119832c650a814e2985287b0f21a0338640bc1742d85a0b01582a84007e0f81e83606a0d01983005e0b80e01a0320480880f),(recBits% 11 0xda3b45686d0518a2f45a8ad14a1d4368650ba1141e83505558aa14c29652aa514628b512a1d43285326644c81582ae554a714d296524a41451e63c8788f0196328640a814c2943e07b0f41e0340670cc1943205e0ba16c2c8580ae1582a83f07c0f01b0350680c41802f03a06c0d01902604808810),(recBits% 11 0x6d25a2b414628bd14a1b43285509a1141e82aac556aa54c29752aa354628b512a2143a8632864cc9191320560aa95429a530a594a292520a39451e83c8788f0198328648a914c2943e07b0f41e43c0680ce1942e85b0b41642c0570ac1542003f07a0f01a8340660c81882f05c0b40e01a03204808810),(recBits% 11 0x6d25a3b434628b515a1d43285d09a1141e832ac556aa954a9852ca554a28e51aa3145a8a512a2143a8650a64cc91902ac554aa14d29852ca514828e5147a0f31e032c648c81522a05307c0f41e0330640bc1742e0590b015c2a84007c0f41e03606a0d0198320620c01782e05a0740d0190240440800f)]
theorem table108_0 : correct roots z108.1 d108_0 k108_0 = true := by decide +kernel
theorem single108_0 : fast roots z108.1 z108.2 d108_0 k108_0 1 = true := by decide +kernel
def q108_0 := quick z108.1 z108.2 d108_0 k108_0 2
theorem step108_0_0 : (pairRows.take 40).all q108_0 = true := by decide +kernel
theorem step108_0_1 : ((pairRows.drop 40).take 40).all q108_0 = true := by decide +kernel
theorem step108_0_2 : (((pairRows.drop 40).drop 40).take 40).all q108_0 = true := by decide +kernel
theorem step108_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q108_0 = true := by decide +kernel
theorem double108_0 : fast roots z108.1 z108.2 d108_0 k108_0 2 = true := by
  change pairRows.all q108_0 = true
  apply joinRows 40 step108_0_0
  apply joinRows 40 step108_0_1
  apply joinRows 40 step108_0_2
  exact step108_0_3
theorem checked108_0 : check roots z108.1 z108.2 d108_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table108_0 single108_0 double108_0
theorem pass108 : certify roots z108.1 z108.2 d108_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked108_0,Bool.and_self]
  · decide +kernel
theorem ready108 : ready (base roots) (OddTwo.Small.colour z108.1) z108.2 := word lab tri pass108
def z109 : ℕ × Shade := ((recBits% 11 0x721640a4720208c10815026043827028850420640a810a09402244448810920c410608a21422804d0851081802984608a0c8180290500980a80f), 2)
def d109_0 : Data := ⟨![[(6, 0), (1, 6), (0, 1), (7, 4), (5, 5)], [(4, 4), (7, 3), (8, 6), (3, 0), (5, 8)], [(6, 1), (1, 5), (8, 4), (2, 6), (4, 7)], [(2, 1), (5, 0), (6, 4), (3, 6), (7, 8)]], ![[[65], [130], [65, 130]], [], [[68], [258]], [[132], [9, 132]]]⟩
def k109_0 : Cache := ![(recBits% 11 0x1b47686d0518a2f45a8ad14a1d4368650aa13422832ac554aa55429852ca554728a512a1942994326648c89582ae558aa94e29a530a41461e63c8788f0196328648c81502985287c0f61e43c0680ce198328640bc1742e0590b01541f83e07a0f01b0350680c81882e05a0740e01a03204c0900f),(recBits% 11 0xda3b436828c517a2943a86d0ba1542683505558aa95429852ca514728d518a2944a8850ea14ca193324560ab9562aa550a714d29852ca514929051ca31451e63c8788ca192320540a714a1f03d0790ce1983285e0b816c2c8580ac1001f03d0780d81a0320620bc1701d03806c0d0190240440800f),(recBits% 11 0x3692d1da1a314568a50da1542684506a0aab155aaa552aa14c29652aa514728d518a2143a8650a64cc91912ac554a714d298524a41471e63c8788f0196328648c81522a0538a614a1ec3d0790cc1943205d0b81682b8560aa1001f03c06c0d41a0320620c01702d03a06c0d0190260480880f),(recBits% 11 0x6d25a3b454628bd16a2b43a86d0ca1742a84d08a0f415552a9550a5d4b28d518a2d4428750ca14ca193322640ac1572aa538a694b294524a414628a3d0798f21e0330650c81522a0538a50f81e83c8670cc1942f05d0b81682c8570ac1542003e07a0d81a0330640c41702d03a0700d81a0240440800f)]
theorem table109_0 : correct roots z109.1 d109_0 k109_0 = true := by decide +kernel
theorem single109_0 : fast roots z109.1 z109.2 d109_0 k109_0 1 = true := by decide +kernel
def q109_0 := quick z109.1 z109.2 d109_0 k109_0 2
theorem step109_0_0 : (pairRows.take 40).all q109_0 = true := by decide +kernel
theorem step109_0_1 : ((pairRows.drop 40).take 40).all q109_0 = true := by decide +kernel
theorem step109_0_2 : (((pairRows.drop 40).drop 40).take 40).all q109_0 = true := by decide +kernel
theorem step109_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q109_0 = true := by decide +kernel
theorem double109_0 : fast roots z109.1 z109.2 d109_0 k109_0 2 = true := by
  change pairRows.all q109_0 = true
  apply joinRows 40 step109_0_0
  apply joinRows 40 step109_0_1
  apply joinRows 40 step109_0_2
  exact step109_0_3
theorem checked109_0 : check roots z109.1 z109.2 d109_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table109_0 single109_0 double109_0
theorem pass109 : certify roots z109.1 z109.2 d109_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked109_0,Bool.and_self]
  · decide +kernel
theorem ready109 : ready (base roots) (OddTwo.Small.colour z109.1) z109.2 := word lab tri pass109
def z110 : ℕ × Shade := ((recBits% 11 0x390b20d22a4348241c12821021c138044288105209410810a0111220418828c11802804c8860a6128228320540a01381602a0500680c), 0)
def d110_0 : Data := ⟨![[(2, 6), (7, 4), (8, 2), (5, 7), (6, 8)], [(3, 2), (1, 6), (8, 3), (6, 4), (4, 7)], [(7, 2), (8, 4), (1, 8), (3, 6), (4, 5)], [(6, 2), (5, 6), (7, 8), (2, 1), (0, 5)]], ![[[288], [12, 288]], [[18], [18, 136]], [[10], [18], [18, 136]], [[65], [129], [20, 65]]]⟩
def k110_0 : Cache := ![(recBits% 11 0x1b436828c517a2b43a86d0ba1542684506a0aab155aaa550a614ba9651ca3145289510a1d42993324644c81572ac554a694c296528a414728c3d0790f11e0330650c91902a4538a50f81ec3d0790f019c330650bc1742e05a0b21602b0550800fc1f03606a0d0198320600bc1702d03a06c0d0130240440800f),(recBits% 11 0x3692d1da1b414628bd15a2943a86d0aa1342283505558aad54a9852ea594aa9451aa3145289510a1d43285324644c81582aa550a714c294524a39451e63c4780cc196328648a914e2985287b0f41e4338660ca1902e05a0b015c2b04007c0f41b0350680c41802f05c0700d81a03204c0900f),(recBits% 11 0x1b4968ed0517a2d4528750da1542684507a0aab1552a9530a5d4b29551ca3545a89510a1d43193324644c81582ae558aa95429c534a594a29251ca31451e63c8788f0198328648c81522a0538a50f41e43c0670ca1902e85a0b015c2b04007c0f0198320620b81681d03806c0d0190260480800f),(recBits% 11 0x3692d1da0a2d4568a50ea1942e85508a0f41a82aac556aa55429852aa514728d516a2943285328648c89582ac554a714d29852ca41471e83cc790f0198328640a814e2943e07b0f41e43c0680ca1902f05d0b816c2d0580ae1582003e07a0f01a8340660c81802e05a06c0d0190240440800f)]
theorem table110_0 : correct roots z110.1 d110_0 k110_0 = true := by decide +kernel
theorem single110_0 : fast roots z110.1 z110.2 d110_0 k110_0 1 = true := by decide +kernel
def q110_0 := quick z110.1 z110.2 d110_0 k110_0 2
theorem step110_0_0 : (pairRows.take 40).all q110_0 = true := by decide +kernel
theorem step110_0_1 : ((pairRows.drop 40).take 40).all q110_0 = true := by decide +kernel
theorem step110_0_2 : (((pairRows.drop 40).drop 40).take 40).all q110_0 = true := by decide +kernel
theorem step110_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q110_0 = true := by decide +kernel
theorem double110_0 : fast roots z110.1 z110.2 d110_0 k110_0 2 = true := by
  change pairRows.all q110_0 = true
  apply joinRows 40 step110_0_0
  apply joinRows 40 step110_0_1
  apply joinRows 40 step110_0_2
  exact step110_0_3
theorem checked110_0 : check roots z110.1 z110.2 d110_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table110_0 single110_0 double110_0
theorem pass110 : certify roots z110.1 z110.2 d110_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked110_0,Bool.and_self]
  · decide +kernel
theorem ready110 : ready (base roots) (OddTwo.Small.colour z110.1) z110.2 := word lab tri pass110
def z111 : ℕ × Shade := ((recBits% 11 0x1c8548a90c8382302a04c0870088910a20426814a1140212418610c11802644c08610818429051096114220320600a01381602a0500700d), 0)
def d111_0 : Data := ⟨![[(5, 4), (1, 5), (2, 1), (6, 8), (8, 3)], [(1, 4), (7, 3), (5, 2), (6, 7), (8, 1)], [(3, 4), (0, 1), (7, 5), (5, 6), (6, 3)], [(3, 3), (4, 1), (2, 4), (7, 6), (8, 5)]], ![[[288], [10, 288], [12, 288]], [[66], [258], [129, 258]], [[33], [65]], [[12], [20]]]⟩
def k111_0 : Cache := ![(recBits% 11 0x6d15a1a2f4568a50da1942a84507a0d415562ab554aa55429852aa514728d518a2944a8850ea1942994324640ac1552a8538a614a29251ca30f41e63c8788cc196328648a915029c3e07b0f41e43c0680ce1943205e0b81682c0570ac1542003f0780d81a8320620bc1702d03a0700d0190260480880f),(recBits% 11 0x368ed0da0a2f4568a50ca1742283d06a0aab1552a8530a5d4b29451ca3546289510a14ca192322640ac1562aa550a714b29251ca30f41e23c0660cb192320548a814c2943e07b0f21e0340670cc1943205e0ba1702d8590b015c2a84007e0f81e83c06a0d0198310600bc1702d03a06c0d01902604808810),(recBits% 11 0x6d25a2b436828c517a2d4568a50ea1b43285d0aa1342283d05558aad54a9852ea554a28e51aa2d45289510a14c999132055cab1552a8534a614b294520a38f41e43c4780cc194324548a50f81ec3d0790d0198328640bc1742e05b0b41602b8550800fc1e83606a0d01883005e0740e01b03204c0880f),(recBits% 11 0x6d1da2b436828bd15a294368650ba1542283d06a0aab1552a9530a554a28e518a2d4528950ea1942993324640ac1572aa550a714d29852ca5149290518a28f41e63c8780cc196328648a814e2985287c0f61e8340640bc1742e05a0b21602b83f07a0d81a8340620c01782e03a0700d0190260440800f)]
theorem table111_0 : correct roots z111.1 d111_0 k111_0 = true := by decide +kernel
theorem single111_0 : fast roots z111.1 z111.2 d111_0 k111_0 1 = true := by decide +kernel
def q111_0 := quick z111.1 z111.2 d111_0 k111_0 2
theorem step111_0_0 : (pairRows.take 40).all q111_0 = true := by decide +kernel
theorem step111_0_1 : ((pairRows.drop 40).take 40).all q111_0 = true := by decide +kernel
theorem step111_0_2 : (((pairRows.drop 40).drop 40).take 40).all q111_0 = true := by decide +kernel
theorem step111_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q111_0 = true := by decide +kernel
theorem double111_0 : fast roots z111.1 z111.2 d111_0 k111_0 2 = true := by
  change pairRows.all q111_0 = true
  apply joinRows 40 step111_0_0
  apply joinRows 40 step111_0_1
  apply joinRows 40 step111_0_2
  exact step111_0_3
theorem checked111_0 : check roots z111.1 z111.2 d111_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table111_0 single111_0 double111_0
theorem pass111 : certify roots z111.1 z111.2 d111_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked111_0,Bool.and_self]
  · decide +kernel
theorem ready111 : ready (base roots) (OddTwo.Small.colour z111.1) z111.2 := word lab tri pass111
def batch : Palette := [z108, z109, z110, z111]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready108
  · exact ready109
  · exact ready110
  · exact ready111
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B108
