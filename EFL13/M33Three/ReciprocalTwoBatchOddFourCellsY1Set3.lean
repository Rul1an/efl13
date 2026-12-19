module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B48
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

def z48 : ℕ × Shade := ((recBits% 11 0x390b20521a4120a094118210260222242484504205408508a091021441882904182288508a0136218428600a2140250490901181882a05209c0b014), 1)
def d48_0 : Data := ⟨![[(5, 5), (7, 8), (0, 2), (4, 0), (8, 6)], [(2, 4), (3, 0), (7, 7), (6, 5), (4, 8)], [(7, 2), (1, 3), (3, 5), (6, 8), (8, 0)], [(1, 5), (6, 2), (8, 8), (5, 3), (2, 0)]], ![[[33], [48], [48, 132]], [[136], [80, 136]], [[258], [9, 258]], [[258], [20, 258]]]⟩
def k48_0 : Cache := ![(recBits% 11 0x1b4768ad0d17a2d4568a50da1742a84506a0aab155aaa550a5d4b29451ca354628a512a2142992322640ac1572ac554aa14e29a530a594a292520a31451e83c4660cb194324540a60f81e83c8780d0198328640bc1702d85a0b21582a84007e0f41e0350680cc190310600b40e81c03404c0800f),(recBits% 11 0x3692d1da2b434628bd15a1d4368650ba1542684507a0d415562ab530a5d4aa8e51aa2d45289510a1942992322640ac1562aa538a614b292518a28f31e43c4780cc196320548a814e2985287b0f41e0338660ca1742d85a0b015c2b04007e0f81b0350680c81802f05a0740d81a0260480880f),(recBits% 11 0x1b4768ad0da0a2f45a8ad14a1b43284507a0d415562ab552a614ba9652aa3946a8c512a2143994324644c81582ac554aa14e298528a494728c5147a0f31e43c4660cb192320548a814e2985287c0f61e43c0680ce1983205e0ba1702d0590b015c2b0550800fc1e83606a0c81882e05a0740e01a0320480880f),(recBits% 11 0x1b49686d0517a2b4528750da1342283505558aad552a9550a5d4b295528a3946a8c516a2543a8650a650c999232055cab15429c534a614929051ca28f41e43c0660ca192320548a714c2943e07b0f41e43c0660ca1902f05d0b816c2c8580ae1582a83f07c0f01b0350680cc1883005c0b40e01b03404808810)]
theorem table48_0 : correct roots z48.1 d48_0 k48_0 = true := by decide +kernel
theorem single48_0 : fast roots z48.1 z48.2 d48_0 k48_0 1 = true := by decide +kernel
def q48_0 := quick z48.1 z48.2 d48_0 k48_0 2
theorem step48_0_0 : (pairRows.take 40).all q48_0 = true := by decide +kernel
theorem step48_0_1 : ((pairRows.drop 40).take 40).all q48_0 = true := by decide +kernel
theorem step48_0_2 : (((pairRows.drop 40).drop 40).take 40).all q48_0 = true := by decide +kernel
theorem step48_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q48_0 = true := by decide +kernel
theorem double48_0 : fast roots z48.1 z48.2 d48_0 k48_0 2 = true := by
  change pairRows.all q48_0 = true
  apply joinRows 40 step48_0_0
  apply joinRows 40 step48_0_1
  apply joinRows 40 step48_0_2
  exact step48_0_3
theorem checked48_0 : check roots z48.1 z48.2 d48_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table48_0 single48_0 double48_0
theorem pass48 : certify roots z48.1 z48.2 d48_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked48_0,Bool.and_self]
  · decide +kernel
theorem ready48 : ready (base roots) (OddTwo.Small.colour z48.1) z48.2 := word lab tri pass48
def z49 : ℕ × Shade := ((recBits% 11 0x1c8148608c1081502603b8270084d04a0840c504a0112222440858c31442845009a10c2143104908c110190310540a0128240280380680c), 0)
def d49_0 : Data := ⟨![[(6, 6), (5, 1), (7, 2), (4, 7), (3, 8)], [(8, 4), (5, 3), (7, 6), (6, 1), (2, 2)], [(2, 5), (8, 7), (5, 2), (6, 4), (1, 1)], [(7, 7), (8, 5), (4, 6), (3, 1), (0, 2)]], ![[[40], [48]], [[260]], [[68], [18, 68]], [[17], [17, 40]]]⟩
def k49_0 : Cache := ![(recBits% 11 0x1b4968ed15a0a3145e8b515a2943a86d0ca1742283d06a0aaad54aa852ea554a28e51aa2d45289510a1942994324644ac1562aa534a614b292520a39461e43c0650c81522a05387a0f21e0340660ca1902f05b0b41642b8560aa0fc1f03d06a0d0198320600bc1702d03a0700d8190260440800f),(recBits% 11 0x3692d1da2a2f45a8750da1742684507a0cab155aa9550a5d4aa9451ca3545289510a18ca192320558aa95429c530a594a29251ca31451e83cc790f019832c650c81522a05287c0f61e83c8670cc1943205d0b816c2d0590b015c2b05507e0f41e03606a0d0198320620c01782d0360680c8130240440800f),(recBits% 11 0x3692d1da0a3145e8b50da1942a84d08a0f415562ab554aa55429852ea594aa8d518a2d4528950ea1942994324644c81582ac530a594a29251ca31451e83cc788f019832c640a91502985287c0f41e43c0680ce1983285d0b61682c8580ae1582003f07c0f41a8340660c41802f05c0b40e01b0340480880f),(recBits% 11 0x6d25a3b456828c517a2d4528750da1542283d05558aa954a9852ea594aa8e51aa3145a8850ea18ca193322640ac1572ac554a714d29852ca514828e518a28f41e63c4780cc194324540a614a1f03c8780d019c328640ba16c2d0580aa1001e83c06c0d01902f05c0b40d81a03204808810)]
theorem table49_0 : correct roots z49.1 d49_0 k49_0 = true := by decide +kernel
theorem single49_0 : fast roots z49.1 z49.2 d49_0 k49_0 1 = true := by decide +kernel
def q49_0 := quick z49.1 z49.2 d49_0 k49_0 2
theorem step49_0_0 : (pairRows.take 40).all q49_0 = true := by decide +kernel
theorem step49_0_1 : ((pairRows.drop 40).take 40).all q49_0 = true := by decide +kernel
theorem step49_0_2 : (((pairRows.drop 40).drop 40).take 40).all q49_0 = true := by decide +kernel
theorem step49_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q49_0 = true := by decide +kernel
theorem double49_0 : fast roots z49.1 z49.2 d49_0 k49_0 2 = true := by
  change pairRows.all q49_0 = true
  apply joinRows 40 step49_0_0
  apply joinRows 40 step49_0_1
  apply joinRows 40 step49_0_2
  exact step49_0_3
theorem checked49_0 : check roots z49.1 z49.2 d49_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table49_0 single49_0 double49_0
theorem pass49 : certify roots z49.1 z49.2 d49_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked49_0,Bool.and_self]
  · decide +kernel
theorem ready49 : ready (base roots) (OddTwo.Small.colour z49.1) z49.2 := word lab tri pass49
def z50 : ℕ × Shade := ((recBits% 11 0x721640a4520a40c10817016022204268250420640a810a0112220424838c31422804d099130214310610c01442804a08c1141882a0520981200c), 1)
def d50_0 : Data := ⟨![[(3, 8), (8, 7), (5, 4), (6, 6), (1, 0)], [(2, 6), (8, 2), (3, 0), (6, 7), (7, 4)], [(4, 2), (7, 6), (8, 0), (2, 4), (1, 5)], [(6, 3), (7, 2), (4, 0), (0, 4), (5, 5)]], ![[[10], [258], [288]], [[12], [12, 129]], [[18], [18, 288]], [[33], [20, 33]]]⟩
def k50_0 : Cache := ![(recBits% 11 0xda4b414628bd16a2943686509a1141e82aac556aa954a9852ea594aa8d518a2d45289510a1d42994324644c81582ac554aa14c296528a494728c3d0798f119832c648a91502985287c0f61e8340670cc1943205d0b61682c8570ac1542003f07c0f41a0330620c01782e03806c0d0190240440800f),(recBits% 11 0x6d25a3b454628bd16a1d4368650aa1342283d05556aa55429752ca5546a8c516a2943a8650a650c9191320560ab15529c530a514928e518a28f41e63c8788f019832c648c81522a0538a50f81e43c0680ce1983285d0b816c2d0590b015c2b04007e0d81a8330620c01702d03a0700d0130240440800f),(recBits% 11 0x1b4968ed0518a2b45286d0ba1542684506a0aab155aaa550a614b29451aa3145289510a1d42994326648c89562aa550a694c296524a414728c5147a0f31e43c4660cb194324640a915029c5307c0f61e83c8680cc1942e05b0b21602b84007c0f41a8340640c01782e05a0740d0190240440800f),(recBits% 11 0x368ed15a1b414628bd16a2b4528750da1942e85509a0f419562ab554aa14c29752ca514728d518a2543a8532864cc89572ac554a714d298524a39461e63c4780cb194324538a50f81ec3c8780d019c3285e0b61682c8560aa1001f83e0780d81a8340660c81782e05a0740d0190260440800f)]
theorem table50_0 : correct roots z50.1 d50_0 k50_0 = true := by decide +kernel
theorem single50_0 : fast roots z50.1 z50.2 d50_0 k50_0 1 = true := by decide +kernel
def q50_0 := quick z50.1 z50.2 d50_0 k50_0 2
theorem step50_0_0 : (pairRows.take 40).all q50_0 = true := by decide +kernel
theorem step50_0_1 : ((pairRows.drop 40).take 40).all q50_0 = true := by decide +kernel
theorem step50_0_2 : (((pairRows.drop 40).drop 40).take 40).all q50_0 = true := by decide +kernel
theorem step50_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q50_0 = true := by decide +kernel
theorem double50_0 : fast roots z50.1 z50.2 d50_0 k50_0 2 = true := by
  change pairRows.all q50_0 = true
  apply joinRows 40 step50_0_0
  apply joinRows 40 step50_0_1
  apply joinRows 40 step50_0_2
  exact step50_0_3
theorem checked50_0 : check roots z50.1 z50.2 d50_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table50_0 single50_0 double50_0
theorem pass50 : certify roots z50.1 z50.2 d50_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked50_0,Bool.and_self]
  · decide +kernel
theorem ready50 : ready (base roots) (OddTwo.Small.colour z50.1) z50.2 := word lab tri pass50
def z51 : ℕ × Shade := ((recBits% 11 0x390b20521a4104a05c0680b011c13814248450820a40e44c85109210410610c118028c4c0850c01482884908c0c41502904c0900680c), 0)
def d51_0 : Data := ⟨![[(2, 5), (8, 6), (7, 2), (3, 4), (5, 3)], [(7, 3), (6, 2), (1, 5), (8, 1), (5, 4)], [(7, 1), (4, 3), (0, 6), (5, 5), (6, 4)], [(4, 8), (3, 7), (2, 3), (6, 5), (8, 2)]], ![[[12], [260], [33, 260]], [[130], [65, 130]], [[17], [65], [48, 65]], [[12], [68], [68, 257]]]⟩
def k51_0 : Cache := ![(recBits% 11 0x6d1da2b414628b50ea1b43285509a1141e82aac552aa14c29752aa3945a8a512a214328532864cc9191320560ab9562aa538a694c296528a494828e518a28f31e43c4780ca192320540a614a1f03d0790f01a0338660bc1742d85a0b215c2b0550800f41b0340640c41782e03a0700d81a0240440800f),(recBits% 11 0x1b45686d0516a2b4528750ba1542683d06a0aab155aaa552a614ba9652aa3545a89510a1d43194326648c81582ae558aa14e29a528a494728a3cc790f11e032c650c91902a0538a50f81e83c8780d019c330650c81782e85a0b015c2b0550800fc1f03c06c0d4198320620c01702d03a0700d81a03204c09010),(recBits% 11 0xda4b45686d0517a2d4568a50ea1b43285d0aa1342283505558aad552a9530a5d4b29551aa3145a89510a18c999232055cab1552a8534a614b294520a30f41e43c0660ca192320548a614a1f03d87a0d019c3205e0ba1702d0580aa1001f83e07a0f01b0350660c81882e05a0740e01a03204c0900f),(recBits% 11 0xda3b45686d0517a2b45286d0ca1742283d05558aad552a8530a5d4a28e51aa3145a8a512a2143a86328648c89582aa538a614a29251ca31451e83cc790cc196328540a714c2943e07b0f41a0338650ba1702d8590b015c2b03f0780d81a8340640c41782d03a0700d0190260480800f)]
theorem table51_0 : correct roots z51.1 d51_0 k51_0 = true := by decide +kernel
theorem single51_0 : fast roots z51.1 z51.2 d51_0 k51_0 1 = true := by decide +kernel
def q51_0 := quick z51.1 z51.2 d51_0 k51_0 2
theorem step51_0_0 : (pairRows.take 40).all q51_0 = true := by decide +kernel
theorem step51_0_1 : ((pairRows.drop 40).take 40).all q51_0 = true := by decide +kernel
theorem step51_0_2 : (((pairRows.drop 40).drop 40).take 40).all q51_0 = true := by decide +kernel
theorem step51_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q51_0 = true := by decide +kernel
theorem double51_0 : fast roots z51.1 z51.2 d51_0 k51_0 2 = true := by
  change pairRows.all q51_0 = true
  apply joinRows 40 step51_0_0
  apply joinRows 40 step51_0_1
  apply joinRows 40 step51_0_2
  exact step51_0_3
theorem checked51_0 : check roots z51.1 z51.2 d51_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table51_0 single51_0 double51_0
theorem pass51 : certify roots z51.1 z51.2 d51_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked51_0,Bool.and_self]
  · decide +kernel
theorem ready51 : ready (base roots) (OddTwo.Small.colour z51.1) z51.2 := word lab tri pass51
def batch : Palette := [z48, z49, z50, z51]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready48
  · exact ready49
  · exact ready50
  · exact ready51
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B48

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B52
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

def z52 : ℕ × Shade := ((recBits% 11 0x1c8348a90c11821022034047008851021242284105a062845008890921041c618a2134260428840c4184300500941182283304a0380680c), 3)
def d52_0 : Data := ⟨![[(3, 1), (6, 7), (4, 0), (2, 6), (8, 4)], [(7, 6), (8, 8), (3, 5), (6, 0), (5, 7)], [(5, 2), (2, 4), (1, 6), (7, 5), (0, 1)], [(8, 7), (1, 2), (7, 0), (6, 4), (5, 6)]], ![[[20], [24]], [[288]], [[129]], [[288], [18, 288], [68, 288]]]⟩
def k52_0 : Cache := ![(recBits% 11 0x6d1da1b4145a8ad14a1b43285d08a0f41a82aac556aa954a9852ca514728d518a2d4528850ea1942994326640ac1562a8538a694c294524a414728a3d0798f11e032c650c91522a0538a614a1f03d8680ca1742d85a0b21582a84007c0f41b0350660c41802f05c0740d0190260480880f),(recBits% 11 0xda2b414628bd16a2943a86d0ca1542684505558aad54a9752ca554728d518a254428750c650c89902b0558aa95429c530a594a29251ca28f31e43c0658c91902a0538a614a1ec3c8780d019c330650c81782e85c0b61682c8580ae1582003f0780d8198320620c01702d03a06c0d0190240440800f),(recBits% 11 0x6d25a3b456868c517a2d45286d0ba1541e83505558aa954aa8530a594a28e516a2943a85328648c89902b055cab14e29a52ca514828e518a28f41e63c8788cc196328540a714c1f03d87a0f21e0338660c81782e85a0b01582a84007e0f81e03606a0cc1903005e0b80e01b0320480800f),(recBits% 11 0x6d1da1a3145e8b515a1d43686509a1141e832ac556aa55429852ea554728d514a2543285328648c89902b0558aa14e298528a494728c514798f21e23c0650c91902a0538a614a1f03d87a0f21a0338660ca1902f05c0b41602b8560aa1001f83e07a0f01b0350640c41802f05a0740e01a03204c09011)]
theorem table52_0 : correct roots z52.1 d52_0 k52_0 = true := by decide +kernel
theorem single52_0 : fast roots z52.1 z52.2 d52_0 k52_0 1 = true := by decide +kernel
def q52_0 := quick z52.1 z52.2 d52_0 k52_0 2
theorem step52_0_0 : (pairRows.take 40).all q52_0 = true := by decide +kernel
theorem step52_0_1 : ((pairRows.drop 40).take 40).all q52_0 = true := by decide +kernel
theorem step52_0_2 : (((pairRows.drop 40).drop 40).take 40).all q52_0 = true := by decide +kernel
theorem step52_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q52_0 = true := by decide +kernel
theorem double52_0 : fast roots z52.1 z52.2 d52_0 k52_0 2 = true := by
  change pairRows.all q52_0 = true
  apply joinRows 40 step52_0_0
  apply joinRows 40 step52_0_1
  apply joinRows 40 step52_0_2
  exact step52_0_3
theorem checked52_0 : check roots z52.1 z52.2 d52_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table52_0 single52_0 double52_0
theorem pass52 : certify roots z52.1 z52.2 d52_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked52_0,Bool.and_self]
  · decide +kernel
theorem ready52 : ready (base roots) (OddTwo.Small.colour z52.1) z52.2 := word lab tri pass52
def z53 : ℕ × Shade := ((recBits% 11 0x1c859072048282504605c05704e0511a11412821021432244448810920c304600a113021842062094120230450640c01502905009412017), 2)
def d53_0 : Data := ⟨![[(6, 1), (8, 5), (1, 4), (5, 0), (2, 3)], [(7, 5), (0, 7), (8, 3), (2, 4), (4, 1)], [(6, 5), (7, 0), (1, 6), (3, 1), (5, 7)], [(7, 4), (5, 8), (6, 3), (3, 6), (8, 1)]], ![[[288], [68, 288]], [[129], [129, 260], [129, 288]], [[10]], [[136], [288], [9, 288]]]⟩
def k53_0 : Cache := ![(recBits% 11 0x1b496828bd16a2943a86d0aa1342283d05558aad552a9550a5d4b295528a3545a8a512a2143a8632864cc91912ae558aa94e29a52ca494828c3c8788f0198328648c815229c5287c0f61e43c0660ca1902f05d0b41642c0570ac1541f83e0780d81a8330640c01782e05a0700d81a03204c0800f),(recBits% 11 0x1b49686d0518a2b4528750da1742a84d08a0aab155aaa552a614b29551ca3545a8850e64cc9191320560ab15429c534a614b294524a39451e63c4780cc196328648c81522a05387a0f21e0330650c81742e05b0b015c2a84007c0f41b0350680c81883005a0740d8190260480880f),(recBits% 11 0x6d1da2b436828c517a2b4528750da1742a84d08a0f41a82aac554aa14c29752ca514728d514a2543a8532864cc91912ae558aa94e29a52ca494828e518798f21e23c0650c91902a0538a60f81e83c8780d019c330640bc1742d8590b01582a84007c0f4198320620bc1702d03a0700d81a03204c0900f),(recBits% 11 0xda3b4545a8ad14a1b43285508a0f41a82aac554a614ba9652aa3946a8b510a1d43194326640ac1572aa550a714d296528a494828c3d0798f0198328640a915029c5287c0f41e4340670cc1943205e0ba1702d85a0b215c2b0550800f81e83c06c0d0198320620b81681d03806c0c8130240440800f)]
theorem table53_0 : correct roots z53.1 d53_0 k53_0 = true := by decide +kernel
theorem single53_0 : fast roots z53.1 z53.2 d53_0 k53_0 1 = true := by decide +kernel
def q53_0 := quick z53.1 z53.2 d53_0 k53_0 2
theorem step53_0_0 : (pairRows.take 40).all q53_0 = true := by decide +kernel
theorem step53_0_1 : ((pairRows.drop 40).take 40).all q53_0 = true := by decide +kernel
theorem step53_0_2 : (((pairRows.drop 40).drop 40).take 40).all q53_0 = true := by decide +kernel
theorem step53_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q53_0 = true := by decide +kernel
theorem double53_0 : fast roots z53.1 z53.2 d53_0 k53_0 2 = true := by
  change pairRows.all q53_0 = true
  apply joinRows 40 step53_0_0
  apply joinRows 40 step53_0_1
  apply joinRows 40 step53_0_2
  exact step53_0_3
theorem checked53_0 : check roots z53.1 z53.2 d53_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table53_0 single53_0 double53_0
theorem pass53 : certify roots z53.1 z53.2 d53_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked53_0,Bool.and_self]
  · decide +kernel
theorem ready53 : ready (base roots) (OddTwo.Small.colour z53.1) z53.2 := word lab tri pass53
def z54 : ℕ × Shade := ((recBits% 11 0xe41c814824148181502604406808e0d09210414825021122224408510820c414610c0144264310610a412c230450880cc1482804a0540a00e), 0)
def d54_0 : Data := ⟨![[(2, 1), (6, 4), (8, 8), (5, 3), (7, 2)], [(7, 4), (5, 7), (4, 1), (6, 2), (2, 6)], [(3, 7), (8, 4), (4, 2), (1, 1), (6, 3)], [(3, 5), (7, 7), (0, 8), (8, 2), (5, 1)]], ![[], [[20], [68], [68, 129]], [[10], [258], [10, 20]], [[9], [129], [257]]]⟩
def k54_0 : Cache := ![(recBits% 11 0xda4b436828c517a2b43a86d0ba1542684506a0aaad552a9550a5d4b29551aa3145a8a510a1d43194326648c81582ae558a714d298528a494828e5147a0f21e23c0660ca1902a4538a614a1f03d87a0f21e0340670cc1782e85b0b41642c0570ac1542003f07a0d81a0330640c01782e05a0740d81a0260480880f),(recBits% 11 0x1b4768ad0517a2d4568a50ea1b43285509a1141e83505558aad552a952ea594aa8d518a2d44a8850c650c89902ac550a714c296528a394628a3d0798f019832c650a915029c5287b0f21e0338650bc1742d85a0b21602a83f07c0f41e03606a0d0198320620bc1702d03806c0d01902604808810),(recBits% 11 0x1b4968ed15a0a3145e8b514a1d43284d08a0f415562ab554aa54c29752ca554a28e518a2d4528950ea1942993322640ab9562aa530a594a29051ca31451e83cc788f019832c650a915029c530a50f81ec3c8680ce1902f05b0b41642c0560800fc1f03d0680cc1883005c0700d81a03204c0880f),(recBits% 11 0x368ad0da0a3145a8ad14a1d43285509a0cab155aaa530a5d4b28e51aa314528850a650c9992322640ac1572ac550a714d29852ca494828c514798f21e232c650c91502985287c0f61e83c8680ce198328640bc1742d85a0b21602a84007e0f41b0350680cc1882e03a0700d0190260480800f)]
theorem table54_0 : correct roots z54.1 d54_0 k54_0 = true := by decide +kernel
theorem single54_0 : fast roots z54.1 z54.2 d54_0 k54_0 1 = true := by decide +kernel
def q54_0 := quick z54.1 z54.2 d54_0 k54_0 2
theorem step54_0_0 : (pairRows.take 40).all q54_0 = true := by decide +kernel
theorem step54_0_1 : ((pairRows.drop 40).take 40).all q54_0 = true := by decide +kernel
theorem step54_0_2 : (((pairRows.drop 40).drop 40).take 40).all q54_0 = true := by decide +kernel
theorem step54_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q54_0 = true := by decide +kernel
theorem double54_0 : fast roots z54.1 z54.2 d54_0 k54_0 2 = true := by
  change pairRows.all q54_0 = true
  apply joinRows 40 step54_0_0
  apply joinRows 40 step54_0_1
  apply joinRows 40 step54_0_2
  exact step54_0_3
theorem checked54_0 : check roots z54.1 z54.2 d54_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table54_0 single54_0 double54_0
theorem pass54 : certify roots z54.1 z54.2 d54_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked54_0,Bool.and_self]
  · decide +kernel
theorem ready54 : ready (base roots) (OddTwo.Small.colour z54.1) z54.2 := word lab tri pass54
def z55 : ℕ × Shade := ((recBits% 11 0x720e40a4548208c0b80d01602382702e0110212420818a1912212308608a21302143084a08c110190310600a81482702c0540680c), 0)
def d55_0 : Data := ⟨![[(4, 7), (6, 3), (8, 1), (7, 2), (5, 8)], [(0, 1), (1, 7), (5, 3), (7, 8), (6, 6)], [(4, 1), (3, 3), (2, 8), (5, 5), (8, 6)], [(8, 4), (7, 6), (6, 1), (2, 3), (1, 5)]], ![[[80], [80, 136], [80, 260]], [[3], [3, 80]], [[48], [9, 48], [12, 48]], [[68], [132], [10, 68]]]⟩
def k55_0 : Cache := ![(recBits% 11 0x368ed0da0a314568a50da1742a84d08a0cab154aa8530a594aa9451ca3145a8a512a1d43285326648ac1572ac550a714c294524a414728a3cc790f1196328648c814e2985287c0f41e4340670cc1942f05d0b816c2c8580ae1582003f07c0f41b0350680cc1903005e0b81681d03806c0d0190260480880f),(recBits% 11 0x1b4968ed0da0a3145e8b515a2943a8650aa1342283aac554aa54c29652aa514728c514a2543a86324644c81572ac554aa14d298528a414728c3cc788f019832c648c81522a05307c0f61e83c8780d019c330650c81782e85c0b41642c0570ac1001f83e0780d41a0320620bc1701c03606809812),(recBits% 11 0x1b45686d0517a2b45286d0ba1542283d06a0aab155aaa530a554a28e51aa3145a8a512a2143a8650a650c99912b055caa95429c534a614b294524a414728c514790f1198328640a914e2985287c0f61e8340670ca1782e85c0b61642b8560800fc1e0350680c81883005a0700d0190260480880f),(recBits% 11 0xda4b4768ad0d18a2d45686d0ca1742684507a0cab155aa852ca5146a8c514a254428732864cc89902b0554a694b294524a414628a3d0798f21e0330658ca1922a4540a714c2943e07b0f41e43c0680cc1943205d0b816c2c0570ac1542003e07a0f01a8340640c41802f05c0b40e81b0320440800f)]
theorem table55_0 : correct roots z55.1 d55_0 k55_0 = true := by decide +kernel
theorem single55_0 : fast roots z55.1 z55.2 d55_0 k55_0 1 = true := by decide +kernel
def q55_0 := quick z55.1 z55.2 d55_0 k55_0 2
theorem step55_0_0 : (pairRows.take 40).all q55_0 = true := by decide +kernel
theorem step55_0_1 : ((pairRows.drop 40).take 40).all q55_0 = true := by decide +kernel
theorem step55_0_2 : (((pairRows.drop 40).drop 40).take 40).all q55_0 = true := by decide +kernel
theorem step55_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q55_0 = true := by decide +kernel
theorem double55_0 : fast roots z55.1 z55.2 d55_0 k55_0 2 = true := by
  change pairRows.all q55_0 = true
  apply joinRows 40 step55_0_0
  apply joinRows 40 step55_0_1
  apply joinRows 40 step55_0_2
  exact step55_0_3
theorem checked55_0 : check roots z55.1 z55.2 d55_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table55_0 single55_0 double55_0
theorem pass55 : certify roots z55.1 z55.2 d55_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked55_0,Bool.and_self]
  · decide +kernel
theorem ready55 : ready (base roots) (OddTwo.Small.colour z55.1) z55.2 := word lab tri pass55
def batch : Palette := [z52, z53, z54, z55]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready52
  · exact ready53
  · exact ready54
  · exact ready55
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B52

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B56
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

def z56 : ℕ × Shade := ((recBits% 11 0x1c85486414819010460840a810e0d1122142081502140214418828c21802845009a132210290510a0124240470640c01402602a0380680c), 0)
def d56_0 : Data := ⟨![[(1, 2), (2, 8), (8, 1), (3, 7), (5, 4)], [(7, 5), (8, 6), (1, 8), (4, 2), (6, 7)], [(6, 5), (7, 7), (2, 4), (5, 2), (3, 8)], [(8, 8), (4, 6), (7, 2), (6, 3), (0, 5)]], ![[[10], [288], [5, 288]], [[258], [20, 258], [80, 258]], [[12], [12, 288]], [[17], [65], [129]]]⟩
def k56_0 : Cache := ![(recBits% 11 0x3686d0518a2f4528750da1742684506a0aab1552a9550a614ba9451ca354628b512a2143a8650a650c9991320560ab9562a8534a614b292520a394628a3cc790f11e0328648c81502985287c0f41e43c0680cc1902f05d0b816c2c8580ae1542003e0780d81982f05c0b40e81c03604c08810),(recBits% 11 0x6d1da2b414628bd16a2943a86d09a1141e82aac556aa94c29752ca554728d516a254428750c648c89902ae558aa95429a52ca514828e5147a0f21e2330658ca192320548a814e2985287c0f41e43c0660ca1902f05b0b41642b0550800fc1f03d06c0d4198320620c01782e05a0740d81a0320480800f),(recBits% 11 0x6d25a2b414628bd15a2943a86d0ca1742684507a0d41555aaa550a614ba9451ca354628a512a2143a8532864cc91912b055caa94e29a52ca494828e5187a0f21e2328648c815229c530a50f61e83c8780d019c3205e0ba1702d85a0b015c2b05507e0f41a8340660c81802e05a0740d0190260480880f),(recBits% 11 0x3692d1da2b434628b515a1b43285d08a0f419562ab550a614ba95528a3946a8b514a1942994324640ac1562aa550a714c296528a39451e63c8780cc194324640a814e2985287c0f61e83c0680ce1983205e0b81682c05707e0f81e83c06c0d41a0330640c01782e05a0700d0190240440800f)]
theorem table56_0 : correct roots z56.1 d56_0 k56_0 = true := by decide +kernel
theorem single56_0 : fast roots z56.1 z56.2 d56_0 k56_0 1 = true := by decide +kernel
def q56_0 := quick z56.1 z56.2 d56_0 k56_0 2
theorem step56_0_0 : (pairRows.take 40).all q56_0 = true := by decide +kernel
theorem step56_0_1 : ((pairRows.drop 40).take 40).all q56_0 = true := by decide +kernel
theorem step56_0_2 : (((pairRows.drop 40).drop 40).take 40).all q56_0 = true := by decide +kernel
theorem step56_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q56_0 = true := by decide +kernel
theorem double56_0 : fast roots z56.1 z56.2 d56_0 k56_0 2 = true := by
  change pairRows.all q56_0 = true
  apply joinRows 40 step56_0_0
  apply joinRows 40 step56_0_1
  apply joinRows 40 step56_0_2
  exact step56_0_3
theorem checked56_0 : check roots z56.1 z56.2 d56_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table56_0 single56_0 double56_0
theorem pass56 : certify roots z56.1 z56.2 d56_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked56_0,Bool.and_self]
  · decide +kernel
theorem ready56 : ready (base roots) (OddTwo.Small.colour z56.1) z56.2 := word lab tri pass56
def z57 : ℕ × Shade := ((recBits% 11 0x390290c8290104a04c0880ee09c0a22426815021412804488810820c308508a01342644c0630a21282404608a1101502904c0900a00d), 3)
def d57_0 : Data := ⟨![[(3, 1), (6, 8), (0, 6), (8, 0), (7, 7)], [(6, 0), (3, 7), (5, 8), (4, 6), (7, 2)], [(5, 2), (1, 4), (8, 7), (7, 5), (2, 6)], [(6, 7), (8, 6), (5, 1), (4, 0), (1, 8)]], ![[[257], [136, 257]], [[24], [24, 130]], [[260], [288], [10, 288]], [[66]]]⟩
def k57_0 : Cache := ![(recBits% 11 0x1b4968ad0da0a3145a8ad14a1d43285d0aa1341555aaa552a5d4b294518a2d4528850ca14ca193324640ac1572ac550a714d298524a41451e83cc790f11e0330658ca1922a4530a50f81ec3d0680ce198328640bc1742e05b0b41602b0550800f81e83606a0cc1883005c0740e01a0260480800f),(recBits% 11 0x6d25a3b436828c517a2d4568a50ea1b43285d0aa1342283505556aa95429752aa5146a8c516a2143a8650a650c91912b055cab15529c534a614b292520a39461e83c4780cc196320548a814c1f03c0660ca1902f05c0b61682c8570aa1001f83e06c0d0190310600bc1681d03806c0d0190240440800f),(recBits% 11 0x1b496868bd14a1d43685509a1141a82aac554aa14b295528a394628a512a1d4328532864cc9191320558aa95429c534a614a292520a39451e83cc790cc196328648a915029c5307c0f61e83c8780ce1983285e0b81682c8580ac1541f83e07a0f01a8340640c41782e05a0700d81a03204c09011),(recBits% 11 0x6d25a3b414628bd16a294368650aa1141e82aac556aa954aa852ea594aa94518a2d45289510a1d43285328648c89582ae558aa94d296524a414728c3d0788f019832c648c81522985287a0f21e0340660ca1902e05b0b41642b8560800f81e83c06a0d0190310600bc1702d03a0700d0190240440800f)]
theorem table57_0 : correct roots z57.1 d57_0 k57_0 = true := by decide +kernel
theorem single57_0 : fast roots z57.1 z57.2 d57_0 k57_0 1 = true := by decide +kernel
def q57_0 := quick z57.1 z57.2 d57_0 k57_0 2
theorem step57_0_0 : (pairRows.take 40).all q57_0 = true := by decide +kernel
theorem step57_0_1 : ((pairRows.drop 40).take 40).all q57_0 = true := by decide +kernel
theorem step57_0_2 : (((pairRows.drop 40).drop 40).take 40).all q57_0 = true := by decide +kernel
theorem step57_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q57_0 = true := by decide +kernel
theorem double57_0 : fast roots z57.1 z57.2 d57_0 k57_0 2 = true := by
  change pairRows.all q57_0 = true
  apply joinRows 40 step57_0_0
  apply joinRows 40 step57_0_1
  apply joinRows 40 step57_0_2
  exact step57_0_3
theorem checked57_0 : check roots z57.1 z57.2 d57_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table57_0 single57_0 double57_0
theorem pass57 : certify roots z57.1 z57.2 d57_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked57_0,Bool.and_self]
  · decide +kernel
theorem ready57 : ready (base roots) (OddTwo.Small.colour z57.1) z57.2 := word lab tri pass57
def z58 : ℕ × Shade := ((recBits% 11 0xe42a454869041181101a02b8270084d04a0640a810a0940216414608a0132260438630a0128248320620a8140250480580a00e), 0)
def d58_0 : Data := ⟨![[(8, 5), (6, 4), (5, 7), (3, 2), (0, 1)], [(3, 4), (5, 6), (4, 5), (7, 3), (2, 7)], [(5, 4), (4, 7), (6, 1), (7, 6), (8, 8)], [(8, 3), (6, 6), (1, 7), (7, 1), (2, 4)]], ![[[40], [65]], [[12], [12, 80]], [], [[258], [12, 258]]]⟩
def k58_0 : Cache := ![(recBits% 11 0x3692d1da1a3145a8ad0da1942e84507a0cab1552a9550a614ba9652aa514728c516a294428650a650c9992320560ab9562a8538a694c29451ca28f41e23c0648c81502985287c0f41e43c0670cc1943205e0ba1702d85a0b015c2b0550800f81e83c06c0d01982f05c0b40e01b0340480880f),(recBits% 11 0xda4b4768ad0517a2d4568a50ea1b43285d0aa1342283d05558aa954a9652aa514728c516a2943a8650a650c89902ae558aa95429c534a614b294524a414728c5147a0f31e0330658ca1522a0538a50f81ec3c8670ca1902f05d0b41642c0560aa0fc1f03606a0cc1882f05c0700d01902604808810),(recBits% 11 0x6d1da2b4345e8b515a2943685d0aa0f41a82aac554aa55429652aa514728c516a2944a8750a650c99902b055caa95429a52ca5149290518a28f41e63c8660cb1922a0538a60f61e83c0680ce1902f05c0b41642c0570aa1001f03d0780d81a8340660c81883005e0b81681d03806c0d01902604808810),(recBits% 11 0x6d25a3b456868bd16a2b43a85d09a1141d562aa552aa14b295528a3945a8a512a1942994326648ab9562a8538a694a292520a39451e83cc790f11e0330650c91902a4540a714c2943e07b0f41e43c0660ca1902f05d0b41642c0570ac1541f83e0780d81a8330640c41802f05c0700d81a0320480800f)]
theorem table58_0 : correct roots z58.1 d58_0 k58_0 = true := by decide +kernel
theorem single58_0 : fast roots z58.1 z58.2 d58_0 k58_0 1 = true := by decide +kernel
def q58_0 := quick z58.1 z58.2 d58_0 k58_0 2
theorem step58_0_0 : (pairRows.take 40).all q58_0 = true := by decide +kernel
theorem step58_0_1 : ((pairRows.drop 40).take 40).all q58_0 = true := by decide +kernel
theorem step58_0_2 : (((pairRows.drop 40).drop 40).take 40).all q58_0 = true := by decide +kernel
theorem step58_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q58_0 = true := by decide +kernel
theorem double58_0 : fast roots z58.1 z58.2 d58_0 k58_0 2 = true := by
  change pairRows.all q58_0 = true
  apply joinRows 40 step58_0_0
  apply joinRows 40 step58_0_1
  apply joinRows 40 step58_0_2
  exact step58_0_3
theorem checked58_0 : check roots z58.1 z58.2 d58_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table58_0 single58_0 double58_0
theorem pass58 : certify roots z58.1 z58.2 d58_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked58_0,Bool.and_self]
  · decide +kernel
theorem ready58 : ready (base roots) (OddTwo.Small.colour z58.1) z58.2 := word lab tri pass58
def z59 : ℕ × Shade := ((recBits% 11 0x348a4148182102a04c0880b011c0a2144084908a10414825021422824448810b20c414820c01442845009a13021c31852092120230440640c41280e), 3)
def d59_0 : Data := ⟨![[(1, 2), (6, 1), (8, 8), (5, 4), (7, 5)], [(4, 2), (7, 4), (3, 1), (8, 5), (2, 8)], [(5, 0), (2, 2), (4, 7), (1, 1), (6, 5)], [(0, 6), (8, 2), (7, 8), (3, 5), (6, 0)]], ![[[66]], [[20], [24], [260]], [[48]], [[9], [9, 66]]]⟩
def k59_0 : Cache := ![(recBits% 11 0x1b49686d0518a2f4528750da1742684506a0aaad552a9550a5d4b295528a354628b510a1d42994326648c81582ae558aa14e29a524a414728a3d0790f0198328648c81522985287c0f61e43c0680cc1943205e0ba1702d8580ae1582a84007e0f81e83c06c0d41a0330620c01782e03a0700d81a03204c08810),(recBits% 11 0x1b4968ad0da0a2b4528750ca1742a84d07a0d415562ab550a5d4b29451ca354628a512a2142994326648c89572ac554aa14d29852ca514929051ca31451e83cc788cc196324640a814e2985287b0f219c3305e0ba1702d8590ae1581f83d0780d81a8330640c41802e03806c0d0190260480880f),(recBits% 11 0x3692d1da2b434628b514a1d42e85509a1141e83505558aad552a9550a614ba9451ca3145a8a512a1d43285326644c81572ac550a614b294520a31451e83c4660cb1922a4540a714c1f03d8790f01a0338640bc16c2d0580ac1542003f07c0f01b0340660c41802f05a0740e01b0260440800f),(recBits% 11 0x3692d1da2a3145e8b514a1d4368650aa1342283aac552aa14c29752aa514728d516a2544286326648c89572ac554aa14d296528a414728c3d0798f21e23c0660ca192320548a814c1f03c8780d019c330650c81782e85c0b61682c8570ac1001f03d0680cc1903105e0700d81a02604808810)]
theorem table59_0 : correct roots z59.1 d59_0 k59_0 = true := by decide +kernel
theorem single59_0 : fast roots z59.1 z59.2 d59_0 k59_0 1 = true := by decide +kernel
def q59_0 := quick z59.1 z59.2 d59_0 k59_0 2
theorem step59_0_0 : (pairRows.take 40).all q59_0 = true := by decide +kernel
theorem step59_0_1 : ((pairRows.drop 40).take 40).all q59_0 = true := by decide +kernel
theorem step59_0_2 : (((pairRows.drop 40).drop 40).take 40).all q59_0 = true := by decide +kernel
theorem step59_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q59_0 = true := by decide +kernel
theorem double59_0 : fast roots z59.1 z59.2 d59_0 k59_0 2 = true := by
  change pairRows.all q59_0 = true
  apply joinRows 40 step59_0_0
  apply joinRows 40 step59_0_1
  apply joinRows 40 step59_0_2
  exact step59_0_3
theorem checked59_0 : check roots z59.1 z59.2 d59_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table59_0 single59_0 double59_0
theorem pass59 : certify roots z59.1 z59.2 d59_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked59_0,Bool.and_self]
  · decide +kernel
theorem ready59 : ready (base roots) (OddTwo.Small.colour z59.1) z59.2 := word lab tri pass59
def batch : Palette := [z56, z57, z58, z59]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready56
  · exact ready57
  · exact ready58
  · exact ready59
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B56

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B60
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

def z60 : ℕ × Shade := ((recBits% 11 0x6914829010460540980b011c1a2142484104a0840c5048891021442083105208308608a21422804c0850c21802904a092120230440640c41200f), 2)
def d60_0 : Data := ⟨![[(5, 4), (2, 7), (6, 1), (8, 8), (0, 6)], [(3, 5), (5, 3), (8, 7), (7, 1), (4, 8)], [(8, 1), (7, 7), (6, 6), (5, 0), (2, 8)], [(1, 4), (7, 6), (3, 8), (6, 0), (4, 1)]], ![[[65], [65, 288]], [[24], [40], [288]], [], [[10], [10, 48]]]⟩
def k60_0 : Cache := ![(recBits% 11 0x1b4968ad0d18a2d4528650ba1541e83505558aad552a9550a614ba96528a3946a8c516a294428750c650c9991320560ab95429c534a594a290514798f21e2330658ca15029c5307c0f61e83c8780d019c3305e0ba1702d0580ae1582a83f07c0f01b0350680cc1903005c0b40e01b0320440800f),(recBits% 11 0x3692d1d18a2f4568a50ea1b42e85509a11415562aa552a614b29551ca314528950ea1942993324644c81582ae558aa14e29a530a5949290518a28f31e43c0660cb1522a0538a50f61e8338660ca1902e85b0b41602b8560800fc1f03d06c0d41a0330620bc1701d03806c0d0190240440800f),(recBits% 11 0x1b4968ad0d17a2d4568750da1742684507a0cab155aaa550a5d4b29451ca354628a512a2143a8532864cc89902ae554aa14e29a52ca51492905147a0f11e0330650c815229c530a50f81ec3d0790f019c330650c81782e85c0b41642c0570ac1541f83d0780d81a0330640c41802f05c06c0d0190240440800f),(recBits% 11 0xda4b4768ad0da0a3145e8b515a2943a86d0ca1342283d06a0aab155aa8530a5d4b29451ca3546289510a1cc9191320560ab1552a8538a614b29251ca31451e63c8780cc196324640a915029c530a50f61e43c0670cc1942e85c0b61602b8560aa1001f83c06c0cc1802e05a0740d81a03204c09010)]
theorem table60_0 : correct roots z60.1 d60_0 k60_0 = true := by decide +kernel
theorem single60_0 : fast roots z60.1 z60.2 d60_0 k60_0 1 = true := by decide +kernel
def q60_0 := quick z60.1 z60.2 d60_0 k60_0 2
theorem step60_0_0 : (pairRows.take 40).all q60_0 = true := by decide +kernel
theorem step60_0_1 : ((pairRows.drop 40).take 40).all q60_0 = true := by decide +kernel
theorem step60_0_2 : (((pairRows.drop 40).drop 40).take 40).all q60_0 = true := by decide +kernel
theorem step60_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q60_0 = true := by decide +kernel
theorem double60_0 : fast roots z60.1 z60.2 d60_0 k60_0 2 = true := by
  change pairRows.all q60_0 = true
  apply joinRows 40 step60_0_0
  apply joinRows 40 step60_0_1
  apply joinRows 40 step60_0_2
  exact step60_0_3
theorem checked60_0 : check roots z60.1 z60.2 d60_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table60_0 single60_0 double60_0
theorem pass60 : certify roots z60.1 z60.2 d60_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked60_0,Bool.and_self]
  · decide +kernel
theorem ready60 : ready (base roots) (OddTwo.Small.colour z60.1) z60.2 := word lab tri pass60
def z61 : ℕ × Shade := ((recBits% 11 0x1c85902915219010460840680b011c0b8044684908a0828044c8490620830c510a1140268428520a21402484808c1141882a0500980a00f), 1)
def d61_0 : Data := ⟨![[(6, 0), (7, 7), (1, 6), (4, 4), (8, 8)], [(2, 5), (6, 4), (4, 2), (5, 0), (1, 7)], [(8, 4), (5, 5), (6, 7), (0, 3), (7, 2)], [(7, 4), (3, 3), (2, 0), (5, 6), (8, 2)]], ![[[258], [20, 258]], [[20], [66]], [[33], [65], [257]], [[12], [132], [260]]]⟩
def k61_0 : Cache := ![(recBits% 11 0x368ed15a1b4145e8b515a2943685d08a0f41555aaa550a614ba9451ca3545289510a1cca19232255cab15529c534a594929051ca30f21e23c0660cb194320548a814e2985287c0f41e4340660c81782d85a0b21582a84007e0f81e83c06c0d4198320620bc1702d03a0700d81a0320480800f),(recBits% 11 0x6d25a2b436828c517a2d4568650ba1542283d06a0aab155aaa552aa14c29752ca5546a8c516a2944a8750ca14ca193320560ab95629a528a494828e3d0788f0194324640a914c2943e0790f019c3285d0b61682c8580ac1542003f07a0d41a0330620c01782d03a0700d81a0240440800f),(recBits% 11 0xda4b4768a8c516a2b43a86d0ca17426832ab554aa55429752ca554a28d518a2d4528750ca14ca193322640ac1572aa550a694b294524a28f41e63c8780cc196320538a50f81ec3d0790f01a0338650c81782e05b0b41642b8560aa0fc1f03d0780d81a8340640c41782e03a06c0d0190260440800f),(recBits% 11 0xda2b436828bd14a1b42e85508a0f41a82aac556aa94c29551ca354628b512a2143194326648c89902b055caa95429a530a594a292520a394628a3d0790f11e0330650c814e2985287c0f61e0340670ca1902f05d0b81682c8570ac1541f83c06c0d41a0320620c01781d0380680c8130240440800f)]
theorem table61_0 : correct roots z61.1 d61_0 k61_0 = true := by decide +kernel
theorem single61_0 : fast roots z61.1 z61.2 d61_0 k61_0 1 = true := by decide +kernel
def q61_0 := quick z61.1 z61.2 d61_0 k61_0 2
theorem step61_0_0 : (pairRows.take 40).all q61_0 = true := by decide +kernel
theorem step61_0_1 : ((pairRows.drop 40).take 40).all q61_0 = true := by decide +kernel
theorem step61_0_2 : (((pairRows.drop 40).drop 40).take 40).all q61_0 = true := by decide +kernel
theorem step61_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q61_0 = true := by decide +kernel
theorem double61_0 : fast roots z61.1 z61.2 d61_0 k61_0 2 = true := by
  change pairRows.all q61_0 = true
  apply joinRows 40 step61_0_0
  apply joinRows 40 step61_0_1
  apply joinRows 40 step61_0_2
  exact step61_0_3
theorem checked61_0 : check roots z61.1 z61.2 d61_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table61_0 single61_0 double61_0
theorem pass61 : certify roots z61.1 z61.2 d61_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked61_0,Bool.and_self]
  · decide +kernel
theorem ready61 : ready (base roots) (OddTwo.Small.colour z61.1) z61.2 := word lab tri pass61
def z62 : ℕ × Shade := ((recBits% 11 0x1c859072052190520209411817019c0223424841052052244288490820e308510a1132260310600a6128248440500941201602a0500700c), 4)
def d62_0 : Data := ⟨![[(5, 2), (8, 1), (6, 6), (7, 0), (4, 3)], [(4, 2), (3, 7), (8, 3), (2, 1), (7, 6)], [(7, 3), (1, 2), (6, 5), (5, 7), (8, 0)], [(1, 0), (0, 6), (5, 8), (2, 2), (6, 3)]], ![[[80], [80, 288]], [[260], [24, 260]], [[66], [288], [129, 288]], [[33], [65], [12, 65]]]⟩
def k62_0 : Cache := ![(recBits% 11 0x1b4968ed1518a2f4528750da1942a84d08a0f415562aa552aa14c29652aa514728c516a2944a8750c644c81582ae554aa14e29a52ca5149290518a28f31e43c4660cb1922a4538a60f61e83c8780ce198328640ba16c2d0580ae1542003e07a0f01b0350680c81802f05c0b40e81c0360680c8130240440800f),(recBits% 11 0xda4b47686d0515a2943a86d0ba1542684506a0aaad552a852ca554a28d518a2d4528850ea18ca193324644ac1562aa550a714d298528a494828e518a28f41e63c8788cb194320548a814e2985287c0f61e8340660ca1742e05b0b215c2b04007c0f01b0340640c41802d03a06c0c8130240440800f),(recBits% 11 0x3686d0517a2d4568a50da1942a84507a0d415562ab554aa54c29752aa3946a8c512a2143993322640ac1572aa550a714a292520a31451e83c8788f0198328648c814e2985287c0f61e43c0680ce198328640bc1742e05a0b21602b8560aa0fc1f03d0780d81a8340640c41802f05c0740d81a03204c0900f),(recBits% 11 0x1b4968ed0da0a3145a8a50ea1b42e84d08a0f415562ab552aa14c29652aa514728d518a2d44a8750a64cc91912ac554aa14d29852ca41451e83cc788f019832c640a91501f03d87a0f21e0340650c81782e85c0b21602b8550800f81e83606a0d01983005e0b40e81b03204c09011)]
theorem table62_0 : correct roots z62.1 d62_0 k62_0 = true := by decide +kernel
theorem single62_0 : fast roots z62.1 z62.2 d62_0 k62_0 1 = true := by decide +kernel
def q62_0 := quick z62.1 z62.2 d62_0 k62_0 2
theorem step62_0_0 : (pairRows.take 40).all q62_0 = true := by decide +kernel
theorem step62_0_1 : ((pairRows.drop 40).take 40).all q62_0 = true := by decide +kernel
theorem step62_0_2 : (((pairRows.drop 40).drop 40).take 40).all q62_0 = true := by decide +kernel
theorem step62_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q62_0 = true := by decide +kernel
theorem double62_0 : fast roots z62.1 z62.2 d62_0 k62_0 2 = true := by
  change pairRows.all q62_0 = true
  apply joinRows 40 step62_0_0
  apply joinRows 40 step62_0_1
  apply joinRows 40 step62_0_2
  exact step62_0_3
theorem checked62_0 : check roots z62.1 z62.2 d62_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table62_0 single62_0 double62_0
theorem pass62 : certify roots z62.1 z62.2 d62_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked62_0,Bool.and_self]
  · decide +kernel
theorem ready62 : ready (base roots) (OddTwo.Small.colour z62.1) z62.2 := word lab tri pass62
def z63 : ℕ × Shade := ((recBits% 11 0xd22a434824148082702602c04704e051121242284104a0840c810a1140222440828c2142260438610c014425049090110190300560981280e), 2)
def d63_0 : Data := ⟨![[(3, 1), (5, 7), (6, 8), (1, 6), (8, 4)], [(8, 6), (7, 8), (1, 5), (0, 7), (6, 1)], [(6, 4), (5, 0), (2, 6), (4, 8), (7, 1)], [(4, 6), (3, 0), (8, 1), (5, 3), (2, 4)]], ![[[10], [10, 48], [10, 288]], [[129]], [[48], [48, 132]], [[24], [48], [24, 260]]]⟩
def k63_0 : Cache := ![(recBits% 11 0x6d1da2b4145e8ad14a1942e85508a0f41a82aab554aa54c29752ca514728c516a2944a8850ea1942994326644c81582ae554aa14e296528a494828c514798f21e0330658ca1522a05287c0f61e83c8680ce198328640bc1702d0590b015c2b04007e0f81e8360660c41782e03a0700d81a0320440800f),(recBits% 11 0x3692d1da1a3145e8b50ea1b42e84d07a0cab155aaa550a614b29451ca354528950a64cc89902ae558aa95429a52ca514728c5147a0f31e43c4780cc196328648c815229c5287c0f61e83c8780d019c330650c81782d85a0ae1582a84007e0f41e03606a0c81882f05c0740d81a03204c0800f),(recBits% 11 0x6d25a3b456828c515a2943a86d0ca1742a84d08a0f41a82aab554aa54ba95528a354628b514a2143a8650a650c91912b055caa94e29a530a494828e5187a0f219832c650c815229c5287c0f41e43c0680ca1902f05c0b61682b8560aa1001f83d0780d81a0330640c41802e05a0740e01902604808810),(recBits% 11 0x3692d0da0a2f4568a50ea1b42e85509a0d41555aaa550a5d4b295528a394628b514a254428750ca14ca193324644ab1552a8538a694c294524a414728c514790f1198328640a914e2985287c0f419c330650bc1742e05b0b21602b03f07c0f01b0350680c81883005e0700d8190240440800f)]
theorem table63_0 : correct roots z63.1 d63_0 k63_0 = true := by decide +kernel
theorem single63_0 : fast roots z63.1 z63.2 d63_0 k63_0 1 = true := by decide +kernel
def q63_0 := quick z63.1 z63.2 d63_0 k63_0 2
theorem step63_0_0 : (pairRows.take 40).all q63_0 = true := by decide +kernel
theorem step63_0_1 : ((pairRows.drop 40).take 40).all q63_0 = true := by decide +kernel
theorem step63_0_2 : (((pairRows.drop 40).drop 40).take 40).all q63_0 = true := by decide +kernel
theorem step63_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q63_0 = true := by decide +kernel
theorem double63_0 : fast roots z63.1 z63.2 d63_0 k63_0 2 = true := by
  change pairRows.all q63_0 = true
  apply joinRows 40 step63_0_0
  apply joinRows 40 step63_0_1
  apply joinRows 40 step63_0_2
  exact step63_0_3
theorem checked63_0 : check roots z63.1 z63.2 d63_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table63_0 single63_0 double63_0
theorem pass63 : certify roots z63.1 z63.2 d63_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked63_0,Bool.and_self]
  · decide +kernel
theorem ready63 : ready (base roots) (OddTwo.Small.colour z63.1) z63.2 := word lab tri pass63
def batch : Palette := [z60, z61, z62, z63]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready60
  · exact ready61
  · exact ready62
  · exact ready63
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B60
