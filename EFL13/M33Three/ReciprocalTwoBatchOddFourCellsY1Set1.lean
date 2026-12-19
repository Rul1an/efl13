module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0xe41a43482414808150260440680a88909a0a4108150214222242c831041862885089810a188308600a2140250490880c81802702c0540a00e), 5)
def d16_0 : Data := ⟨![[(5, 4), (6, 7), (1, 3), (7, 1), (2, 6)], [(2, 4), (7, 6), (6, 1), (8, 8), (5, 7)], [(4, 0), (5, 3), (8, 4), (3, 1), (1, 2)], [(6, 6), (3, 2), (0, 0), (8, 1), (7, 7)]], ![[], [[132]], [[10]], [[257], [24, 257], [136, 257]]]⟩
def k16_0 : Cache := ![(recBits% 11 0x1b4968ed15a1a2f45a8ad14a1d43685508a0f41a82aac554aa54b295528a3945a8a512a1942994326648ab9562a8538a694a292520a39451e83cc790f1196328648a915029c5307c0f61e83c0670ca1902e85b0b41642b8560aa0fc1f03d0780d81a8330640c41802f05c0b40e01b03204c09010),(recBits% 11 0x1b45686d0518a2d4568650ba1542683d05558aad5529852ca3946a8c514a254428750a650c99912b055caa94e296528a494828c514790f11e032c650c815029c530a50f61e83c8780d019c330650bc1742e05a0b21602b0550800fc1f03d06c0d41a0330640c41782e05a0700d81a02604808810),(recBits% 11 0x1b4968ed0518a2f45686d0ba1542684506a0aab154aa8530a5d4b295528a354628b514a254428750a650c99912ae558aa95429a530a594a292520a394628a3d0798f2198328640a814e2943e07a0f21a0338660ba1702d8590ae1582003e07a0f01a0330620bc1702d03a0700d81a0320480800f),(recBits% 11 0x3692d15a1b414628ad14a1942e85509a0caad552a852ea594aa9451aa3145a8a510a1942994326648c89582ae558a714d29852ca494828c3d0798f21e23c0660cb1942a4540a50f61e83c0680ce198328640bc1742e05b0b21582a84007e0f81e03606a0c81883005a0700d0190260480800f)]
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
def z17 : ℕ × Shade := ((recBits% 11 0x390240c1281701a023827028891020940c508a01122224408510718428c4c89810c214420620c2180298450620a8148250480580a80c), 2)
def d17_0 : Data := ⟨![[(4, 6), (7, 3), (8, 7), (5, 5), (3, 1)], [(2, 5), (4, 3), (7, 7), (8, 6), (6, 1)], [(6, 3), (5, 1), (7, 8), (0, 0), (1, 7)], [(5, 0), (1, 5), (3, 4), (8, 3), (2, 1)]], ![[[24], [136]], [[68], [80]], [[3], [33], [65]], [[260], [18, 260]]]⟩
def k17_0 : Cache := ![(recBits% 11 0x6d25a1b414628bd15a2943a86d0ba1542683505554aa14c29752ca514728d518a2944a8850ea14ca192322560ab9552a8538a694c296528a494828e518a28f41e43c4650c91902a4530a50f61e4340670cc1942f05d0b816c2c8580ae1581f83e07a0f01a8340660c01782d03a0700d81a0240440800f),(recBits% 11 0x6d25a2b436828c516a2b43a8650ba1542683d06558aad54a9852ea554728d516a2944a8850ca14c99922ae554a694c296528a414728c5147a0f31e43c0660cb194324640a91502985287c0f61e0340670cc1782e85c0b41642c0570aa1001f83e07a0d81a0330640c41802f05a0740d81a0240440800f),(recBits% 11 0x3692d1da2b414628bd16a2b45286d0ba1542683d06a0aab155aa9550a614aa9451aa2d4528950ca14ca193324644ab9562aa534a614b2925187a0f31e43c0660cb19029c5287b0f41e43c0680ce1943205c0b61682c8570ac1542003f07c0f41e0350680cc1903105e0b80e81b0340640880f),(recBits% 11 0x3692d15a1a2b4528750ca1542683d05558aad5429752ca554728d518a2944a8850ca14ca193324640ab9562aa550a714d294524a414728c5147a0f31e2330658c91522a0538a60f81ec3c8780ce198328640bc1742e0590b015c2b05507e0f41e03606a0c81882e05a0700d81a0320480880f)]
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
def z18 : ℕ × Shade := ((recBits% 11 0x1c8748a90c1181101a023824448851021242081902910214420828c21802845009a132260420600a21402504908c114220330520580680c), 0)
def d18_0 : Data := ⟨![[(1, 4), (5, 2), (6, 7), (8, 3), (0, 8)], [(7, 1), (5, 6), (3, 4), (4, 2), (6, 8)], [(6, 3), (8, 4), (7, 2), (5, 8), (2, 6)], [(4, 4), (3, 5), (8, 7), (1, 8), (7, 3)]], ![[[3], [65], [65, 258]], [[24]], [[260], [40, 260]], [[136], [18, 136]]]⟩
def k18_0 : Cache := ![(recBits% 11 0x1b4968ad0518a2d4528750ca1741e83505558aad54aa8530a5d4b295528a3946a8c516a2143a8650a650c9991320560ab9552a8538a694b2905147a0f31e43c0660ca1902a0538a50f81ec3d0790f01a0330650c81782e85c0b61602b05507e0f81e83c06c0d41a03005e0b81681c03606808810),(recBits% 11 0xda4b4768ad0518a2d4568a50ea1b43285d09a1141e83505558aad54a9852ea594aa8e51aa3145a89510a1cc919132055cab15529a530a594a28e518a28f41e43c0660cb1902a4540a70f81e4340660ca1902f05c0b41642b8560aa0fc1e83c06c0cc190310600b81681d0380680c8130240440800f),(recBits% 11 0x1b4968ad0517a2943a86d0ca1542684507a0aab155aa9550a5d4aa9451ca3545a8a510a1942994326648c89572ac554a714d29852ca494828c3d0790f11e0330650c915229c530a50f81ec3d0790f019c330650ba1702d85a0b21602b8560aa0f81e83c06c0d4198320620c01782e05a0700d81902604808810),(recBits% 11 0x3692d1da1b414628bd15a2943a85d0aa1342282aab550a5d4b294518a2d4528850ea1942994326648c89582ae558aa95429c530a514929051ca31451e83cc790cb194320548a814e2985287c0f61e8338660ca1782e05b0b21602b04007c0f01b0340640c41802f05a0740e01b0340440800f)]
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
def z19 : ℕ × Shade := ((recBits% 11 0x721d2190520209411821011112214408410520840a50089110214424841071823005109a132218428840a2128230450620c0140260480580680c), 1)
def d19_0 : Data := ⟨![[(8, 4), (5, 8), (3, 6), (0, 0), (7, 3)], [(6, 4), (3, 8), (4, 7), (7, 6), (8, 3)], [(1, 2), (6, 3), (2, 8), (4, 5), (8, 6)], [(5, 2), (7, 4), (2, 0), (6, 6), (1, 8)]], ![[[40], [3, 40], [40, 129]], [[136]], [[20], [68], [68, 258]], []]⟩
def k19_0 : Cache := ![(recBits% 11 0x1b4968ed1518a2f45a8ad0ea1942e84d07a0caad54aa852ea594aa9451aa3145a8a50ea1942994326648c89902b055cab1552a8538a694c296528a494728a3cc790f019832c548a714a1f03c8780d019c330650c81782e85c0b61642b05507e0f41e03606a0cc1903105c0b40e81b0340440800f),(recBits% 11 0x1b4768ad0da0a2f4568a50da1942e85508a0f41a82aac550a614b295528a394628b514a2543a8650a650c99912b055cab15529c534a594929051c798f11e0330658ca1522a0530a50f81ec3c0680ce1943205e0ba16c2c8560aa0fc1f03c06c0d41a0320620c01782d03a0700d81a0240440800f),(recBits% 11 0x368ad0da0a2f4568a50da1942e84507a0d415562ab554aa55429852ea554a28e518a2d44a8850ea18ca192320560aa14e29a530a494828a3d0790f019832c650c91902a4540a714c2943e07a0f21e0340650bc1702d8570ac1542003f0780d81a8340660c41782e05a0740e01a03204c09011),(recBits% 11 0x3692d1da2b434628bd15a2943685d0aa1342283d06a0aab155aaa550a614ba9451aa3145289510a1cca192322640ac1552a8530a594a28e518a28f41e63c8788cc196328548a814e2983e07b0f21e0340670ca1742e05a0b215c2b0550800fc1e83c06a0d0198320620c01782e05a0740e0190240440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B16

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0x390b20521a4120a40c11808e0511a0a412815021122224408410620a30c5009a10c214420620c218028049090118190310520580a00f), 0)
def d20_0 : Data := ⟨![[(6, 5), (1, 7), (0, 2), (3, 4), (8, 8)], [(6, 8), (4, 6), (1, 5), (8, 7), (7, 4)], [(7, 1), (5, 3), (2, 8), (3, 5), (6, 4)], [(8, 4), (5, 5), (2, 3), (4, 2), (7, 7)]], ![[[3], [10]], [[130], [68, 130]], [[40], [136], [40, 68]], [[260], [33, 260]]]⟩
def k20_0 : Cache := ![(recBits% 11 0x6d1da2b436828bd15a294368650aa1141a82aaa552aa14c29752ca554a28e51aa3145289510a1942994326648c89582ae558a714d298524a41461e63c8788f0198328648c81522a05287c0f41e0340670cc1943205e0ba1702d0590ac1542003e07a0f01b0320620b81681d0380680900f),(recBits% 11 0x1b4968ad0518a2d4568a50ea1742a84d07a0d41555aaa552a5d4b295528a354528850ea1942994326648ac1562aa538a694b292520a38f41e63c8660cb194324640a914e2985287c0f41e0340670cc1902f05d0b41602b8550800fc1f03c06c0d4198320620c01782e05a0740e01a03204c09010),(recBits% 11 0xda4b4768ad0518a2f4568a50ea1b43285d0aa1342283d06558aa54c29752aa3946a8c516a2544287326648c89902ae554aa14d29852ca414728c5147a0f31e0330650a915029c5287c0f41e43c0680ce1942f05d0b81682c0570ac1542003d0780d81a0330640c41782e05a0740d0190260480800f),(recBits% 11 0x3692d1da2a314568750da1942e84d08a0f41955aaa552aa14ba95528a354628b514a2143285328648c89902ae554aa14e29a530a594a292520a394628a3d0790f019832c650c815029c5287a0f21e0340650c81782d85a0b215c2b04007e0f41e0360680cc190310600bc1702d03a0700c8130240440800f)]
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
def z21 : ℕ × Shade := ((recBits% 11 0x720e40a4548608c0a811011c138170088509a0640a508a0110212420838c31442804d0850c0148288500920ac130150280380680c), 0)
def d21_0 : Data := ⟨![[(1, 6), (5, 1), (7, 5), (6, 4), (8, 8)], [(6, 2), (3, 7), (4, 6), (7, 1), (8, 4)], [(7, 4), (5, 3), (8, 7), (2, 6), (0, 5)], [(5, 6), (4, 4), (2, 5), (3, 3), (1, 1)]], ![[[258], [68, 258]], [[24], [136], [24, 260]], [[5], [129]], [[24], [40], [18, 40]]]⟩
def k21_0 : Cache := ![(recBits% 11 0x6d1da2b4145e8b515a2943685d08a0f415562ab552aa14ba95528a3946a8b512a2143194322640ac1562a8538a614b28e518a28f31e43c0660cb1902a4540a714a1f03d87a0f01a0338660ca1902f05d0b816c2c8580ae1582a84007e0f81e83c06a0d01983105e0b81681d03806c0d01902604808810),(recBits% 11 0xda3b45686d0517a2d45686d0ca1742a83d06a0aab15529852ca554a28e518a2d4528950ca14ca193322560ab15529c534a614b292520a39461e83cc788f019832c650c81522a0538a60f81e0340670c81782e85b0b21602b0550800fc1f03c06c0d41a0320600bc1681d03806c0d0190260480880f),(recBits% 11 0xda4b476828c515a2943685d0aa1141a82aac556aa954a9852ca554728d518a2d43a86326648c89902b0558aa95429c534a614a29051ca31451e83cc790f0196328640a814e2943e07b0f41e43c0680ca1902f05d0b816c2d0580ae1582a84007c0f41e03606a0d0198320600bc1701b0320480800f),(recBits% 11 0x6d25a3b456868c517a2b45286d0ba1542283d06a0aab1552a9550a614ba95528a354628b514a254428750c650c99902ae554aa14c296528a494828e518a28f41e63c8660c91522a0538a60f41e0340670c81742e05a0b21602b8550800f41e0340660c81882f05a0740d0190240440800f)]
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
def z22 : ℕ × Shade := ((recBits% 11 0xd219010460840a81301dc0b80440849052094108190294228250089111214410618a21342604308510818830850092118198260480540680c), 1)
def d22_0 : Data := ⟨![[(5, 2), (1, 8), (6, 5), (0, 0), (8, 7)], [(2, 7), (3, 3), (5, 0), (8, 5), (7, 8)], [(5, 6), (6, 8), (7, 5), (2, 0), (4, 3)], [(8, 4), (7, 2), (6, 0), (3, 7), (4, 5)]], ![[[33], [257], [33, 66]], [[12], [260], [48, 260]], [[48], [68], [48, 132]], [[80], [80, 132]]]⟩
def k22_0 : Cache := ![(recBits% 11 0x1b4768ad0d17a2d4568a50da1942a83d05558aad552a9550a614ba9652aa5146a8c514a2543a8650a64cc89902b055caa95429c534a514928c5147a0f31e4330658ca19229c5307c0f61e83c8780d019c330650c81782e85c0b215c2b0550800fc1f03c06c0d01903105c0b40e81b03404c0880f),(recBits% 11 0x6d25a1b414628b50ea1942e85507a0d41555aaa550a5d4b29551aa3145a8850ea1942994326648c89582ae558aa94e29a530a594a292520a394628a3cc788f019832c640a91502983e07b0f41e0340670cc1942f05d0b816c2d0590b015c2b05507e0f81b0350640c41782d03a0700d81a0260480880f),(recBits% 11 0xda4b4768ad0d16a2b4528750da1942e84d08a0f415562ab552aa14c295528a3946a8b514a2544286326648c81582ac538a694c294524a414728a3cc790cc196328648a915029c5307b0f41e4330650c81742e05b0b41602b8560aa1001f03c06c0d0198320620c01702d03a06c0d0190240440800f),(recBits% 11 0xda4b4768ad0d18a2f45a8ad0ea1b43285d09a1141e832ac554aa14c29752ca394628a512a2143a85322640ac1572aa550a714d296524a414628a3cc790f11e0330650c915229c530a50f41e43c0670cc1943205d0b81682c0570ac1001f03d0780d81983205e0b81681d03806c0c8130240440800f)]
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
def z23 : ℕ × Shade := ((recBits% 11 0x1a4720a40c8082502a04c0470488910212422825042072824408510820a410608c01442844c88610818029050094118228310600a81482804a0580a814), 3)
def d23_0 : Data := ⟨![[(2, 0), (1, 1), (6, 6), (8, 2), (5, 8)], [(3, 0), (5, 1), (1, 8), (7, 2), (6, 7)], [(4, 7), (0, 4), (5, 0), (7, 1), (2, 8)], [(8, 5), (7, 7), (4, 8), (6, 0), (3, 4)]], ![[[68], [258], [68, 288]], [[10]], [[5], [129], [129, 288]], [[136], [80, 136]]]⟩
def k23_0 : Cache := ![(recBits% 11 0xda2b436828c516a2b43a85509a0f415562ab554aa55429852ea554728d518a294428750ca14ca191320560ab94e29a528a494828c514798f21e23c0658c91902a0538a614a1f03d87a0f01a0338660ca1782e85c0b41642c0560aa1001f83e07a0d81a8340640c41782e05a0740e01b03404c09011),(recBits% 11 0x6d1da2b414628bd16a2b4528750da1742a84d08a0f415562aa552a614b295528a3945a8a512a1942992322640ab9562a8534a594a29051ca31451e83cc790f019832c650a915029c5287c0f61e8340670cc1943205e0ba16c2d0590b015c2b0550800fc1f03d06a0cc1882f05c0700d81a03204c09010),(recBits% 11 0x6d25a3b4345e8b514a1d4368650ba1542683d05558aa954aa852ca554a28e518a2d4528750a650c9992322558aa95429c534a614b294524a414728a3d0798f119832c648c81522a05287c0f41e4338660ca1782e85c0b21602b83f07c0f41e03606a0d0198310600bc1681c03604c0900f),(recBits% 11 0xda4b4768a8bd16a2b43a86d0ca1742684507a0caad5529852ea594a28e51aa3145289510a14ca191320560ab1552a8538a614b29251ca31451e83cc788f0196328648c81522a0538a60f61e43c0680ce1942e85b0b41642c0560aa0fc1f03d0780d41a0320600bc1702d03a0700d8190260440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B20

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B24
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

def z24 : ℕ × Shade := ((recBits% 11 0x39029152082502a04c0570688910a2042484103205222420831052083045109a132260428840c418429849090118220310600a41200e), 0)
def d24_0 : Data := ⟨![[(5, 1), (2, 6), (7, 4), (1, 8), (4, 7)], [(6, 6), (5, 5), (4, 4), (7, 3), (8, 8)], [(3, 8), (6, 3), (2, 1), (8, 7), (5, 6)], [(1, 5), (6, 4), (0, 8), (7, 2), (8, 3)]], ![[[20], [20, 40]], [], [[12], [12, 258]], [[3], [257], [66, 257]]]⟩
def k24_0 : Cache := ![(recBits% 11 0x3692d1da2b434628bd14a1d43285509a1141e83505556aa55429852ea514728b514a2544285326648c89902b055cab15429c530a594828e518a28f31e43c4660cb1922a4540a714c1ec3d0780cc1902e05b0b41602b8560aa1001f83e0780d81a0330640c41802f05c0740e01b03204c0800f),(recBits% 11 0x6d1da2b4145e8ad14a1b43285d08a0f41a82aac554aa55429852ca514728c516a2944a8750c650c99912b055cab15529c534a614b292520a39461e83cc780cc196320548a714a1f03d8790ce1943205e0b61682c8580aa1001f03d0780d81a8340660c81883005e0b81681d03806c0d0190260480800f),(recBits% 11 0xda2b436828c515a2943285d0aa1341e83505558aa954a9852ea554a28e51aa3145a8a510a1d4328532864cc91902b055caa14e29a528a494728a3cc790f11e032c650c915029c5287b0f41e4340670ca1782e85c0b41642c0570ac1542003f06c0d41a0330620c01701d0380680c8130240440800f),(recBits% 11 0xda3b45686d0517a2d45286d0ca1741a82aac554aa55429852ca554728c516a254328532864cc91902b0558aa14e29a530a494828a3d0790f11e0330658ca1902a0530a50f81ec3d0790f01a0338650c81742e05b0b21602b03f07c0f41e0360680cc1883005c0b40e81c03406409812)]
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
def z25 : ℕ × Shade := ((recBits% 11 0x721641c8148a4041181502203b814448810920840c814a114022042c83105208308608a31322603005308a1101502904a0580a00e), 1)
def d25_0 : Data := ⟨![[(5, 7), (8, 3), (6, 6), (4, 2), (7, 8)], [(1, 7), (7, 0), (8, 6), (3, 3), (4, 4)], [(5, 4), (7, 3), (2, 7), (1, 2), (6, 0)], [(2, 6), (3, 7), (8, 0), (6, 3), (5, 5)]], ![[[48], [48, 257]], [[10], [18], [10, 132]], [[132], [18, 132], [66, 132]], [[12], [12, 80]]]⟩
def k25_0 : Cache := ![(recBits% 11 0x3692d1da2a3145a8a50ea1b43285508a0f41555aaa552aa14ba9652aa5146a8c516a294428650a650c89902b055caa95429a52ca51492905187a0f1196328648a915029c5307c0f41e43c0660ca1902f05c0b61682c8570aa1001f83e07a0f01b0350660c81882f05c0b40e81c0360680c8130240440800f),(recBits% 11 0x1b4968ed0da0a3145e8ad14a1d43685d09a1141a82aac554aa14ba96528a3946a8c512a2142993324644c81582ae558aa95429c534a614b292520a39461e63c4780cc194324640a915029c5287a0f21e0338660ca1902e85c0ae1582a84007c0f01b0330620bc1702d03a0700d81a03204808810),(recBits% 11 0x3692d1da2b434628ad14a1d43285d0aa1342283d06a0aab155aaa550a614ba8e518a2944a8850ea14c9992322640ab9552a8530a594a290518a28f41e63c8788cc196328648a814e2983e07b0f41e43c0680ce1943205c0b61682c8580ae1541f83d0780d81a0330640c41782e05a0740e01a03204c08810),(recBits% 11 0x1b47686d0518a2f45686d0ba1542684506a0aaad552a8530a5d4b29551ca354628b514a254428750c648c89902b0558aa94e29852ca514928e514798f21e232c650c81502985287c0f61e83c0680ce1983285e0ba16c2d0590ae1582a84007e0d81a8340620c01782d03806c0d0130240440800f)]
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
def z26 : ℕ × Shade := ((recBits% 11 0x390b20e40a454824148182304204c0670688910a1041482102a0422242083105208304600a010a184290510941101902905005c0700d), 1)
def d26_0 : Data := ⟨![[(6, 4), (7, 0), (2, 5), (5, 7), (4, 8)], [(5, 5), (1, 7), (3, 8), (7, 2), (6, 3)], [(3, 7), (6, 6), (4, 5), (7, 4), (8, 8)], [(1, 8), (0, 5), (8, 0), (2, 7), (5, 4)]], ![[[80]], [[10], [130], [10, 33]], [[136]], [[5], [257], [5, 288]]]⟩
def k26_0 : Cache := ![(recBits% 11 0x1b4968ad0da0a3145e8ad14a1d4368650ba1542684507a0cab155aaa550a614ba9451ca3545289510a1d42993324560ab95529c534a614b29251ca30f21e23c0660ca192320548a714c2943d87a0f21e0338650c81742e05b0b015c2b0550800fc1e83606a0d0198320620c01782d0380680c8130240440800f),(recBits% 11 0xda4b4768ad0d17a2d4568a50ea1942a84d08a0f41a82aac552aa14c29652aa514728c50ea1942993324644c81562aa550a694c294520a39451e63c8788cc196324548a714c1f03c8780d019c330650c81782e85c0b41642c0570ac1542003f07a0f01a8320620c01702d03a0700d0190260480880f),(recBits% 11 0x6d1da2b4145e8b515a294368650ba1541e83505558aa94c29652aa514728b514a2543a8650a650c99902b055cab15429c534a614a292520a38f41e63c4780cc196328648a915029c530a50f81ec3c8680ce1902f05b0b41642c0560aa1001f03d06c0d41a0330620c01782e03806c0d0190260480880f),(recBits% 11 0x1b47686d0518a2b4528750da1742282aac556aa954aa8530a594aa9451ca3546289510a1d42994326644c81582ac554aa14e29a530a594928e514798f21e23c0658ca192320540a714a1f03d87a0f21e0340660ca1902e85c0b61642c0570aa0f81e83c06c0d41a0330620c01681d03604c09011)]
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
def z27 : ℕ × Shade := ((recBits% 11 0x721d21a4120a40c8082504605406808e09c0a21422841052082804448510921041c610c0140214310610a4124230450880c81802b04c0500680c), 2)
def d27_0 : Data := ⟨![[(5, 8), (2, 7), (1, 6), (6, 0), (7, 4)], [(4, 3), (5, 4), (3, 0), (7, 7), (1, 1)], [(7, 1), (8, 0), (6, 5), (2, 8), (3, 7)], [(6, 4), (5, 3), (4, 0), (8, 1), (0, 6)]], ![[[66]], [[40], [17, 40], [40, 132]], [[12], [12, 129]], [[80], [3, 80]]]⟩
def k27_0 : Cache := ![(recBits% 11 0xda4b4768a8c517a2943685d0aa1342283d06a0aaad552a9550a5d4b29451aa2d4528750ca14ca192322640ac1562a8538a514928e5187a0f31e43c4660cb194324548a814e2983e07b0f21e0338660c81782e85b0b41642c0570aa1001f83e0780d81a8330600bc1702d03a0700d8190260480800f),(recBits% 11 0x6d25a2b414628bd16a2b45286d0ca1542684507a0d415562a9550a614b295518a2d4528950ca14c9992322560ab9562aa550a614b294524a414728c5147a0f31e432c640a915029c5287c0f61e4340670cc1742e05b0b215c2b04007e0f41e0350660c81883005a0700d81a03204808810),(recBits% 11 0x368ed15a0a3145a8a50ea1b43285509a1141555aaa552a614b29551ca3545a89510a1cca193322560aa95429a52ca514928c5147a0f31e23c0658ca1922a4540a714c2943d87a0f21e0340660ca1902f05d0b816c2d0580ae1582a83d0780d0198320600bc1702d03a06c0d0130240440800f),(recBits% 11 0x3692d15a0a2d4568a50ea1942e83d06a0aab155aaa552aa14c29752ca514728d518a2d4528850ca14ca1912b055cab15529c534a614b29051ca30f41e63c0660ca1902a0538a50f61e43c0680ce1942f05d0b61682c0560aa1001f83e07a0f01b0350680cc1903005e0b80d81a0320480880f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B24

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B28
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

def z28 : ℕ × Shade := ((recBits% 11 0x721641a434820941182102a0340470088d0520840c4488590620a308510a1140264438620c014c25049090110190310500940a814), 0)
def d28_0 : Data := ⟨![[(4, 3), (8, 2), (2, 5), (6, 7), (1, 6)], [(6, 2), (7, 3), (0, 7), (2, 1), (5, 5)], [(3, 4), (8, 1), (1, 3), (7, 2), (5, 6)], [(4, 2), (6, 5), (5, 3), (8, 8), (7, 7)]], ![[[18], [260], [18, 257]], [[5]], [[10], [258]], []]⟩
def k28_0 : Cache := ![(recBits% 11 0x1b4968ed15a0a3145286d0ca1542684505558aad552a9550a614ba95528a3545a8a512a2143a8650a650c91912b0554aa14c296528a394628a3d0798f21e2330650c91902a4540a714c2943e07b0f21a0338650b816c2c8580ae1581f83d0780d41a0330640c41802f05a0740e01a0240440800f),(recBits% 11 0x1b4768ad0da0a314568a50ea1b43285d0aa1141a82aac556aa95429852ca5146a8c514a254428532864cc91912b0558aa94e29a530a5949290518798f21e23c0658c91902a0530a50f61e83c8780d0198328640bc1742d85a0b21582a84007c0f41e0360680cc190310600b80e8190260480800f),(recBits% 11 0x6d1da2b414628bd16a2943a86d09a1141e82aac554aa54c29652aa514728b514a2543a8632864cc9191320560ab9562aa538a694b294520a394628a3cc790f1196328648a814e2985287c0f61e83c8680ce198328640bc1742d85a0b21602b85507e0f81e83606a0c41782e03a0700d0190260480800f),(recBits% 11 0x6d25a1b4145a8ad14a1d43285d0aa1341e82aaa552aa14ba9652aa5146a8c514a2143a8650a650c99922b055cab15429c530a514929051ca28f41e63c4658c91902a4530a50f81ec3d0680cc1942e85c0b61642c0570ac1001f83e07a0f01b0350680cc190310600bc1701d0380680c8130240440800f)]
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
def z29 : ℕ × Shade := ((recBits% 11 0x1c8590690c8382504204c08808e09102124228410520840a810a114128044085109182300510a110c214420630a4120230440620c0150290500980a80f), 1)
def d29_0 : Data := ⟨![[(2, 8), (3, 5), (5, 2), (6, 3), (7, 0)], [(4, 0), (1, 2), (5, 5), (0, 6), (8, 4)], [(6, 5), (7, 8), (8, 0), (2, 6), (4, 2)], [(7, 2), (6, 8), (8, 7), (1, 4), (3, 0)]], ![[[12]], [[17], [17, 258]], [[260], [24, 260]], [[10]]]⟩
def k29_0 : Cache := ![(recBits% 11 0x1b4968ed0d18a2f45a8750ca1742a84d08a0f41a82aab554aa14ba9652aa354628a50ea1942994324644c81582ac554a714c296528a394628a3d0788f019832c640a91502985287c0f61e8340670cc1942f05d0b816c2d0590b015c2a84007c0d81a8340640c41802f05a0740e01a02604808810),(recBits% 11 0x368ed0da0a2f4568a50da1942a83d06a0aab155aaa552aa14c29752ca554a28e51aa2944a8750ca14ca193324644ac1572ac554aa14e298528a494728c3d0798f1198324640a914c2943e07b0f41e4338660ca1782e85c0b21582003f07c0f41e03606a0d01902f05c0b40e81b03204c0880f),(recBits% 11 0x6d25a3b414628ad0ea1b42e85509a1141a82aac556aa95429852ca514728d518a254428750a64cc91912b0558aa94e29852ca494828c3cc790f11e0330650c91902a4540a714c2943d87a0f0198328640ba1702d85a0b015c2b04007c0f41e03606a0d0198320620c01782e05a06c0d0190260480880f),(recBits% 11 0xda4b476828c517a2b4528750ba1542684506a0aaad552a9530a5d4aa8e518a2d44a8850ea18ca193320560ab9562a8538a614a29051ca28f41e63c8788f0196328648c81522a0530a50f61e83c0680cc1943205e0b816c2d0590b015c2b05507e0f81e83c0660c81782e05a0740e01b03404c0880f)]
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
def z30 : ℕ × Shade := ((recBits% 11 0x1a4320a0941182102a04407704e05c022144084d0520428644883104182300510a0130218428600a2128248460640c4150290500540a00d), 4)
def d30_0 : Data := ⟨![[(6, 3), (8, 1), (7, 6), (4, 7), (2, 5)], [(6, 6), (8, 3), (7, 5), (3, 8), (5, 2)], [(5, 0), (1, 8), (0, 7), (7, 2), (4, 5)], [(6, 1), (2, 0), (5, 8), (8, 6), (1, 3)]], ![[[260], [136, 260]], [[40], [136], [33, 136]], [[3], [3, 40], [3, 48]], [[66], [33, 66], [66, 257]]]⟩
def k30_0 : Cache := ![(recBits% 11 0x3692d1da2b4145a8a50da1942a84d08a0f415562ab552a5d4aa9451ca3545a8a512a2142994324644ab9562aa538a694c296520a39461e83c8788cb194324640a91502985287c0f41e0330650c81782d85a0b215c2b05507e0f41e0360680cc190310600bc1702d03806c0d0130240440800f),(recBits% 11 0x1b4768ad0518a2f45a8a50ea1b42a84d07a0aab15429852aa514728d516a2944a8850ca14ca192322560ab9562aa538a694c296524a41461e63c8780c91902a0538a60f81e83c8780ce198328640bc1742e05b0b21602b8560aa1001f03d06c0d0198320620bc1702d03a0700d8190240440800f),(recBits% 11 0x1b4968ed15a1a3145e8ad14a1b43285509a11415562aa552aa14c296528a394628a512a1942993324640ac1572ac554aa14e29a530a414628a3cc790f1196328648a91502983d87a0f21e0330650c81742e05a0b01582a84007e0f81e83c06c0d4190310600b80e81c0340640980f),(recBits% 11 0x3692d0da0a3145a8a50ca1742a84d06a0aaad552a9550a614ba9451aa3145a8a512a2143a8632864cc89582ae558a694c292520a39461e63c4780cc196324640a914c2943e07b0f41e4340670cc1902e05b0b41642c0570ac1542003e0780d41a0330640c41802f05a0700d8190240440800f)]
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
def z31 : ℕ × Shade := ((recBits% 11 0x390b20521a410460540981101dc138170088508a10414824a091222042c830c3144260430840c4184250450880c8188300480580a80d), 0)
def d31_0 : Data := ⟨![[(5, 3), (3, 8), (8, 4), (1, 5), (7, 1)], [(5, 6), (4, 7), (6, 1), (7, 4), (2, 8)], [(5, 2), (7, 8), (0, 7), (8, 1), (6, 6)], [(8, 6), (4, 1), (3, 5), (1, 3), (2, 4)]], ![[[40], [40, 130]], [[48], [48, 65]], [[257], [80, 257]], [[18], [24], [24, 132]]]⟩
def k31_0 : Cache := ![(recBits% 11 0xda4b476868c517a2b4528750ba1542684505556aa95429752ca554628b514a2143a8650a650c9992322640ac1562aa550a714c294524a414628a3d0798f219832c548a714c1f03d87a0f01a0338660ca1902f05b0b41642c0570ac1001f83e0780d81a0320600bc1681d03806c0d0190260440800f),(recBits% 11 0x1b4968ed15a1a2f45a8ad14a1d4368650aa1141e83505558aa954aa852ca554a28e518a2d44a8750ca14ca19332055caa95429a52ca514928c514798f2198328648a915029c5307c0f61e8338660c81782e05a0b21602b85507e0f81e03606a0d0198320620c01702d03806c0d0130240440800f),(recBits% 11 0x3692d15a1a3145a8ad0ea1742a84d05558aad5529852ea594a28d518a2944a8850a64cc91912ae558aa95429a530a514828c5147a0f31e4330658ca1922a4540a60f61e83c8780d019c330650c81782e85c0b61682c8580ac1542003f07a0f01b0350680cc1903105c0b40e01a03204c09010),(recBits% 11 0xda4b4768ad0d17a2d4568750ca1742684507a0cab155aa9550a594aa9451ca3145a89510a1d4328532864cc91902ae554aa14e29852ca514828e518a28f41e63c8780cb192320548a814c2943e07b0ce1983205c0b41642b85507e0f41e0360660c81883005a0700d81a0260440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B28
