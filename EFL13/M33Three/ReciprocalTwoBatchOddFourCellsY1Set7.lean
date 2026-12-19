module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B112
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

def z112 : ℕ × Shade := ((recBits% 11 0x1c859029048182502a04c087048850921142081ca1911214420831051843044c89810c214420620c2180250440640c4158250480580a00d), 0)
def d112_0 : Data := ⟨![[(5, 5), (8, 8), (2, 1), (7, 6), (4, 3)], [(8, 3), (1, 6), (5, 1), (6, 7), (3, 5)], [(7, 1), (3, 4), (4, 2), (6, 3), (5, 8)], [(1, 1), (7, 3), (2, 8), (0, 4), (8, 6)]], ![[[48], [48, 260]], [[66], [258], [66, 288]], [[80], [136], [80, 136]], [[129], [260], [129, 258]]]⟩
def k112_0 : Cache := ![(recBits% 11 0x6d25a3b454628bd14a1d4368650aa1342283d05558aa954aa8530a554a28e518a2d4528950ea14c9992320560ab9552a8538a694c296524a394628a3c8788cc196328648a915029c5307b0f41e43c0670ca1902e85c0b61682c0560aa1001e83c06c0d41a0320600bc1702d03a0700d0130240440800f),(recBits% 11 0xda4b476868c517a2d4568750ca1342283d06556aa954aa8530a594aa9451ca354628a512a2143a8650a650c9191320560ab1552a8530a514928e5147a0f31e032c648c81522985287a0f21e0340670cc1943205e0ba1702d0590b01582a83f07c0f01a8340640c01782e03806c0d0190260480880f),(recBits% 11 0xda3b436828c517a2d4528750da1942e85509a1141e83505558aad4c29752ca554728d518a2d4428750c644c81582aa550a714c296528a494728c514798f11e032c650c815029c530a50f81ec3c0680ce1943205e0ba1682c8580ac1001f83e0780d41a0320620bc1681d03806c0d0190260480800f),(recBits% 11 0x6d1da2b436828ad14a1b43285d07a0d415562ab554aa14c297528a3946a8c512a14ca193322640ac1572aa550a714d29852ca394628a3cc790f11e0330658ca192320548a714c2943e07b0f41e43c0680ce1943205e0b816c2c8570ac0fc1e83c06c0d41983105e0b40e81a03204c08810)]
theorem table112_0 : correct roots z112.1 d112_0 k112_0 = true := by decide +kernel
theorem single112_0 : fast roots z112.1 z112.2 d112_0 k112_0 1 = true := by decide +kernel
def q112_0 := quick z112.1 z112.2 d112_0 k112_0 2
theorem step112_0_0 : (pairRows.take 40).all q112_0 = true := by decide +kernel
theorem step112_0_1 : ((pairRows.drop 40).take 40).all q112_0 = true := by decide +kernel
theorem step112_0_2 : (((pairRows.drop 40).drop 40).take 40).all q112_0 = true := by decide +kernel
theorem step112_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q112_0 = true := by decide +kernel
theorem double112_0 : fast roots z112.1 z112.2 d112_0 k112_0 2 = true := by
  change pairRows.all q112_0 = true
  apply joinRows 40 step112_0_0
  apply joinRows 40 step112_0_1
  apply joinRows 40 step112_0_2
  exact step112_0_3
theorem checked112_0 : check roots z112.1 z112.2 d112_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table112_0 single112_0 double112_0
theorem pass112 : certify roots z112.1 z112.2 d112_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked112_0,Bool.and_self]
  · decide +kernel
theorem ready112 : ready (base roots) (OddTwo.Small.colour z112.1) z112.2 := word lab tri pass112
def z113 : ℕ × Shade := ((recBits% 11 0xe42c8390290d2082302a03b8270088504206226424820c21402684c8850c418028049090118228320620c0158150280380680c), 0)
def d113_0 : Data := ⟨![[(4, 8), (6, 6), (8, 5), (2, 4), (5, 7)], [(3, 4), (7, 8), (6, 7), (8, 6), (0, 5)], [(2, 5), (4, 2), (7, 3), (3, 6), (5, 8)], [(1, 5), (8, 1), (5, 3), (7, 6), (6, 4)]], ![[[48], [68]], [[129], [257], [12, 257]], [[24], [136], [68, 136]], [[130], [258], [48, 130]]]⟩
def k113_0 : Cache := ![(recBits% 11 0x6d1da1b414628ad14a1d42e85509a11419562ab554aa55429852ca554a28e51aa3145a8a512a1d4328532864cc91582ac538a694c294524a414728a3c8788cb194324640a814e2985287c0f61e4340660ca1782e85c0b61642c05707c0f41e03606a0d0198310600bc1702d03a06c0d0190240440800f),(recBits% 11 0x1b4968ad0da0a3145a8ad14a1d43285d07a0aab155aaa530a5d4b29451ca354628a510a1cca193322640ac1572a8538a694b294520a31451e83cc790f119832c650c915029c530a50f61e83c8680ce198328640bc1742e05b0b415c2b0550800fc1e83606a0d01802f05c0700d81a0320480800f),(recBits% 11 0x368ed15a1b414628bd16a1d4368650ba1542283d06a0aab15429852ea554728d516a2944a8850ca14ca193324640ab9562aa538a694c294524a414728c514798f21e0328648c815029c5287c0f41a0338660bc1742d0590ae1542003e07a0d0198320620bc1702d03a0700d0130240440800f),(recBits% 11 0x3692d1da0a3145e8b514a1b43284d08a0f415562aa552aa14c29652aa514728c50ea1942993324644c81572ac554aa14d29852ca414728a3cc788f019832c640a91502985287c0f61e83c8680ce1983205e0ba16c2c8570ac1542003f07c0f41e03606a0d0198310600bc1702d03a0700d01902604808810)]
theorem table113_0 : correct roots z113.1 d113_0 k113_0 = true := by decide +kernel
theorem single113_0 : fast roots z113.1 z113.2 d113_0 k113_0 1 = true := by decide +kernel
def q113_0 := quick z113.1 z113.2 d113_0 k113_0 2
theorem step113_0_0 : (pairRows.take 40).all q113_0 = true := by decide +kernel
theorem step113_0_1 : ((pairRows.drop 40).take 40).all q113_0 = true := by decide +kernel
theorem step113_0_2 : (((pairRows.drop 40).drop 40).take 40).all q113_0 = true := by decide +kernel
theorem step113_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q113_0 = true := by decide +kernel
theorem double113_0 : fast roots z113.1 z113.2 d113_0 k113_0 2 = true := by
  change pairRows.all q113_0 = true
  apply joinRows 40 step113_0_0
  apply joinRows 40 step113_0_1
  apply joinRows 40 step113_0_2
  exact step113_0_3
theorem checked113_0 : check roots z113.1 z113.2 d113_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table113_0 single113_0 double113_0
theorem pass113 : certify roots z113.1 z113.2 d113_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked113_0,Bool.and_self]
  · decide +kernel
theorem ready113 : ready (base roots) (OddTwo.Small.colour z113.1) z113.2 := word lab tri pass113
def z114 : ℕ × Shade := ((recBits% 11 0xe42c8148690480825025c138170084d04a0840c5088890820e30c5109a132214308520a214022030056098128160280380680c), 1)
def d114_0 : Data := ⟨![[(8, 7), (6, 6), (5, 5), (4, 3), (7, 2)], [(2, 3), (1, 4), (7, 6), (6, 0), (3, 5)], [(8, 8), (2, 0), (5, 3), (1, 5), (4, 6)], [(3, 7), (0, 3), (5, 0), (8, 6), (6, 5)]], ![[], [[130], [136], [136, 260]], [[18], [48], [5, 48]], [[9], [257]]]⟩
def k114_0 : Cache := ![(recBits% 11 0xda4b476868c517a2d45686d0ca1742684507a0caad552a9550a5d4b295528a3145a8a510a1d43285328648c81572ac550a714d298528a494828e5147a0f11e0330658c91902a0530a50f41e43c0680cc1942f05c0b61682c8570ac1542003f07c0f41e03606a0d0198320620c01782d03a0700d01902604808810),(recBits% 11 0x1b4968ed15a1b414628bd16a1d4368650aa1341e83505552aa14c29752aa3946a89510a14ca192320560ab15529c530a514928e518a28f41e63c8788f0196328640a915029c530a50f61e83c8780d019c330650bc1702d0590b015c2b05507e0f81e8350680c81802e05a0700d81a0260480880f),(recBits% 11 0x1b4968ed0d18a2f45a8750ca1742684507558aad552a8530a5d4b28e516a2944a8850ea1942993324644c81582ae558aa14e29852ca514929051ca30f31e2330658c91902a4540a614a1ec3d0790f019c330640b81682c0570ac1542003f07c0f01b0340660c01782e05a0740d8190260440800f),(recBits% 11 0x6d25a1b414628b515a2943a8650ba1542682aac556aa54c29752ca554a28e51aa3145289510a1d42993324644c81572ac554aa14d29852ca514828e5147a0f31e23c0660cb1922a4540a50f81ec3d0790d019c330650bc1742d85a0b21602b8550800fc1f03d06c0d41a0330620bc0e01b03204c09011)]
theorem table114_0 : correct roots z114.1 d114_0 k114_0 = true := by decide +kernel
theorem single114_0 : fast roots z114.1 z114.2 d114_0 k114_0 1 = true := by decide +kernel
def q114_0 := quick z114.1 z114.2 d114_0 k114_0 2
theorem step114_0_0 : (pairRows.take 40).all q114_0 = true := by decide +kernel
theorem step114_0_1 : ((pairRows.drop 40).take 40).all q114_0 = true := by decide +kernel
theorem step114_0_2 : (((pairRows.drop 40).drop 40).take 40).all q114_0 = true := by decide +kernel
theorem step114_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q114_0 = true := by decide +kernel
theorem double114_0 : fast roots z114.1 z114.2 d114_0 k114_0 2 = true := by
  change pairRows.all q114_0 = true
  apply joinRows 40 step114_0_0
  apply joinRows 40 step114_0_1
  apply joinRows 40 step114_0_2
  exact step114_0_3
theorem checked114_0 : check roots z114.1 z114.2 d114_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table114_0 single114_0 double114_0
theorem pass114 : certify roots z114.1 z114.2 d114_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked114_0,Bool.and_self]
  · decide +kernel
theorem ready114 : ready (base roots) (OddTwo.Small.colour z114.1) z114.2 := word lab tri pass114
def z115 : ℕ × Shade := ((recBits% 11 0x390b20e40a454864040a81101602222426821032042804488810b20c308510a013221c318520a2124240450620c01201602a0500700d), 1)
def d115_0 : Data := ⟨![[(8, 2), (1, 7), (4, 0), (7, 3), (2, 4)], [(6, 2), (5, 6), (8, 8), (3, 7), (4, 5)], [(6, 7), (7, 2), (1, 4), (0, 0), (5, 3)], [(8, 4), (6, 3), (3, 2), (5, 7), (7, 6)]], ![[[18], [260], [18, 260]], [[24], [40], [40, 66]], [[65]], [[136]]]⟩
def k115_0 : Cache := ![(recBits% 11 0x1b4968ed15a1a2f4568750da1942683d06554aa55429652aa514728c514a2543a8650a650c999132055cab1552a8538a694c294520a394628a3cc788f019832c650c91902a4540a714c2943e07b0f21e0338650c81782d0590b01581f03d0780d81a8320620c01782e05a0700d8190260480880f),(recBits% 11 0x1b4968ed0518a2f4568a50da1742a84d08a0d415562aa552aa14c29752aa514728d518a2d4528850ea1942993324644ab9562aa538a694b292520a39461e63c8780ca1902a4540a50f21e0338660c81742e05b0b41602b8560800f81e83c06c0d0198320620bc1702d03a06c0d0190260480880f),(recBits% 11 0x1b4768ad0da0a3145a8ad14a1d43685d0aa0f41a82aac556aa14c29752ca514728d514a2543a8532864cc91912b055cab15529c534a594928c3cc788f0196328648c814e2985287c0f61e83c8780d019c330650c81742d85a0b215c2a83f07c0f41e0360660c81882f05c0b40e81b03404c0800f),(recBits% 11 0x1b4968ad0d18a2f45a8ad0ea1b43285d09a1141d55aa952ea594aa9451aa3145a8a510a1d4328532864cc91902b055cab15429c534a614a292520a38f41e43c4660c91902a4538a614a1f03d8790f019c330650c81782e85c0b41642c0560aa1001f83c06c0d4198320620c01702d03a06c0d0190240440800f)]
theorem table115_0 : correct roots z115.1 d115_0 k115_0 = true := by decide +kernel
theorem single115_0 : fast roots z115.1 z115.2 d115_0 k115_0 1 = true := by decide +kernel
def q115_0 := quick z115.1 z115.2 d115_0 k115_0 2
theorem step115_0_0 : (pairRows.take 40).all q115_0 = true := by decide +kernel
theorem step115_0_1 : ((pairRows.drop 40).take 40).all q115_0 = true := by decide +kernel
theorem step115_0_2 : (((pairRows.drop 40).drop 40).take 40).all q115_0 = true := by decide +kernel
theorem step115_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q115_0 = true := by decide +kernel
theorem double115_0 : fast roots z115.1 z115.2 d115_0 k115_0 2 = true := by
  change pairRows.all q115_0 = true
  apply joinRows 40 step115_0_0
  apply joinRows 40 step115_0_1
  apply joinRows 40 step115_0_2
  exact step115_0_3
theorem checked115_0 : check roots z115.1 z115.2 d115_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table115_0 single115_0 double115_0
theorem pass115 : certify roots z115.1 z115.2 d115_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked115_0,Bool.and_self]
  · decide +kernel
theorem ready115 : ready (base roots) (OddTwo.Small.colour z115.1) z115.2 := word lab tri pass115
def batch : Palette := [z112, z113, z114, z115]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready112
  · exact ready113
  · exact ready114
  · exact ready115
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B112

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B116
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

def z116 : ℕ × Shade := ((recBits% 11 0x1c859072048190104205407704e0110212422825042062825008910820a308510a1132210308520a012c1982a0500941201602a0500700d), 1)
def d116_0 : Data := ⟨![[(6, 6), (2, 3), (8, 2), (1, 0), (5, 7)], [(7, 2), (8, 6), (2, 0), (6, 8), (3, 7)], [(7, 8), (5, 0), (4, 6), (8, 5), (6, 7)], [(1, 7), (3, 4), (5, 8), (0, 5), (7, 0)]], ![[[288], [3, 288]], [[12], [132]], [], [[10], [129], [18, 129]]]⟩
def k116_0 : Cache := ![(recBits% 11 0xda3b414628bd14a1d42e85509a1141a82aac556aa954aa8530a5d4b28e518a2944a8850ea1942994326648ac1572ac538a614b292520a30f31e43c4780cb194324540a714c2943e07b0f21e0340670cc1902f05c0b61682c8570ac1542003f07c0f01b0340660c81883005e0b40e01b03204c08810),(recBits% 11 0x6d25a3b456828c517a2943a86d0ca1542683d05556aa954a9852ea3946a8c516a254428750c650c9191320560aa95429c530a594a29251ca30f41e63c8788f0196328640a915029c530a50f61e83c8680ce1943205e0b816c2d0590b01582a83d0780d41a0330640c01782e05a0700d0190260480880f),(recBits% 11 0x1b4968ad0518a2d4568a50ea1942e85509a0f419562ab554aa54c29752aa3946a8c516a254428750c64cc89902ae558aa95429a530a594a29051ca31451e83cc780cc196320548a814e2943e07b0f21e0340650c81782e85b0b21602a84007e0f81e8360680cc190310600bc1702d03806c0d0190260480800f),(recBits% 11 0xda4b47686d0518a2f45a8ad14a1d43686509a0d41555aaa550a5d4b295528a354628b50ea14ca193324644c81582ae558aa14e29a530a594928e518a28f41e63c0660cb1902a4530a50f81ec3d0780d0198328640bc1742d8570ac1542003f0780d81a03105e0b40e81b03404c08810)]
theorem table116_0 : correct roots z116.1 d116_0 k116_0 = true := by decide +kernel
theorem single116_0 : fast roots z116.1 z116.2 d116_0 k116_0 1 = true := by decide +kernel
def q116_0 := quick z116.1 z116.2 d116_0 k116_0 2
theorem step116_0_0 : (pairRows.take 40).all q116_0 = true := by decide +kernel
theorem step116_0_1 : ((pairRows.drop 40).take 40).all q116_0 = true := by decide +kernel
theorem step116_0_2 : (((pairRows.drop 40).drop 40).take 40).all q116_0 = true := by decide +kernel
theorem step116_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q116_0 = true := by decide +kernel
theorem double116_0 : fast roots z116.1 z116.2 d116_0 k116_0 2 = true := by
  change pairRows.all q116_0 = true
  apply joinRows 40 step116_0_0
  apply joinRows 40 step116_0_1
  apply joinRows 40 step116_0_2
  exact step116_0_3
theorem checked116_0 : check roots z116.1 z116.2 d116_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table116_0 single116_0 double116_0
theorem pass116 : certify roots z116.1 z116.2 d116_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked116_0,Bool.and_self]
  · decide +kernel
theorem ready116 : ready (base roots) (OddTwo.Small.colour z116.1) z116.2 := word lab tri pass116
def z117 : ℕ × Shade := ((recBits% 11 0x390a41c1282302a04c0880ae0511a1242082103205284500891112204288490618430450099130218428840c41843004b0880c81482504805c0700c), 6)
def d117_0 : Data := ⟨![[(1, 0), (4, 3), (3, 5), (5, 4), (8, 1)], [(2, 2), (1, 4), (6, 3), (7, 0), (8, 5)], [(6, 1), (5, 5), (0, 0), (8, 3), (7, 7)], [(6, 8), (2, 1), (7, 3), (5, 0), (4, 2)]], ![[[40], [18, 40], [20, 40]], [[132], [65, 132]], [[33]], [[20], [20, 136]]]⟩
def k117_0 : Cache := ![(recBits% 11 0x1b45686d0517a2d4568a50da1942e84507a0d415562ab552aa14c29752aa5146a8c516a254428750ca14ca193320560ab9562aa550a714d29852ca494728c5147a0f21e0324640a914e2985287c0f61e0340670cc1782e85c0b015c2a84007a0f01b0350660c41802d03a0700d81a03204c09010),(recBits% 11 0x368ed15a1b4145e8b515a1b43285508a0f419562aa552aa14b29551ca314528950ea1942993322640ac1572aa538a694a292520a28f41e63c8788f019832c650c91902a4540a714c2943e07b0f41e43c0680cc1942f05d0b81682c8580ae1582a84007e0f81b0350680c41802e05a0740e01b0340480880f),(recBits% 11 0x1b4968ad0518a2d4568a50ca1742a84d06a0aaad552a9550a5d4b29451aa3145a8850ca14ca19332455cab15529c534a614b292520a30f41e63c8780cc196328540a50f61e83c8780d019c328640bc1742e05b0b41642c0560800fc1f03d0780d81a8340660c81882e05a0740e01a03204c0900f),(recBits% 11 0xda4b456868c517a2d4528750da1942e85508a0f41a82aac556aa54c297528a3946a8a512a2143285326648c89582ae558a714d29852ca494828e518790f11e0330650c815229c530a50f61e83c8780cc1902e85c0b61602b8550800fc1f03c06a0d0198320620c01702d03a0700d8130240440800f)]
theorem table117_0 : correct roots z117.1 d117_0 k117_0 = true := by decide +kernel
theorem single117_0 : fast roots z117.1 z117.2 d117_0 k117_0 1 = true := by decide +kernel
def q117_0 := quick z117.1 z117.2 d117_0 k117_0 2
theorem step117_0_0 : (pairRows.take 40).all q117_0 = true := by decide +kernel
theorem step117_0_1 : ((pairRows.drop 40).take 40).all q117_0 = true := by decide +kernel
theorem step117_0_2 : (((pairRows.drop 40).drop 40).take 40).all q117_0 = true := by decide +kernel
theorem step117_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q117_0 = true := by decide +kernel
theorem double117_0 : fast roots z117.1 z117.2 d117_0 k117_0 2 = true := by
  change pairRows.all q117_0 = true
  apply joinRows 40 step117_0_0
  apply joinRows 40 step117_0_1
  apply joinRows 40 step117_0_2
  exact step117_0_3
theorem checked117_0 : check roots z117.1 z117.2 d117_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table117_0 single117_0 double117_0
theorem pass117 : certify roots z117.1 z117.2 d117_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked117_0,Bool.and_self]
  · decide +kernel
theorem ready117 : ready (base roots) (OddTwo.Small.colour z117.1) z117.2 := word lab tri pass117
def z118 : ℕ × Shade := ((recBits% 11 0x1c85906904829010460840a7048891020840c815021122224408490820c410608c0136214310610c01442504808e0c8148250480500700d), 0)
def d118_0 : Data := ⟨![[(6, 8), (8, 7), (3, 6), (4, 1), (7, 2)], [(8, 2), (4, 4), (6, 6), (7, 8), (5, 7)], [(6, 2), (5, 1), (0, 4), (8, 8), (2, 6)], [(1, 7), (7, 3), (2, 5), (5, 6), (3, 8)]], ![[[24]], [], [[5], [33], [33, 260]], [[136], [3, 136]]]⟩
def k118_0 : Cache := ![(recBits% 11 0x6d25a3b456828c517a2d4528750da1942a84d08a0f41555aa9550a5d4b295528a3145a8a510a1d42994324644ac1572ac538a694c296524a414728c3d0790f11e0330658c91902a0538a614a1f03c0660ca1902f05c0b61682c8570ac1001f83d0780d4198320620c01702d03a06c0d0190260480800f),(recBits% 11 0x1b4768ad0d18a2f45a8ad0ea1b43284d08a0f419562aa552aa14c29652aa514728c516a2943a8650a650c99902ae554aa14e29a52ca5149290518a28f31e43c0658ca192320540a714c1ec3d0780d019c3305e0ba1702d0590ae1542003f07c0f01b0350680cc1883005e0b81681d03806c0d0190260480800f),(recBits% 11 0xda4b456828b515a2943a85d0aa1341a82aac556aa954aa852ea594aa9451ca354628a512a214328532864cc91912ae558aa94e29a530a59492905187a0f31e43c0660cb194320548a80f81ec3d0790f019c330650bc1742e05b0b41642b05507e0f41e03606a0d0198310600b81681c0320480800f),(recBits% 11 0xda4b436828c517a2943a86d0ca1742684507a0d41555aa8530a5d4a28e51aa3144a8850e650c9992322640ac1572aa538a694c292520a31451e83c8780ca192320548a714c2943d87a0f21a0338650c81782e85b0b015c2b05507e0f41e0350680cc1802f05a0740e01a03204c08810)]
theorem table118_0 : correct roots z118.1 d118_0 k118_0 = true := by decide +kernel
theorem single118_0 : fast roots z118.1 z118.2 d118_0 k118_0 1 = true := by decide +kernel
def q118_0 := quick z118.1 z118.2 d118_0 k118_0 2
theorem step118_0_0 : (pairRows.take 40).all q118_0 = true := by decide +kernel
theorem step118_0_1 : ((pairRows.drop 40).take 40).all q118_0 = true := by decide +kernel
theorem step118_0_2 : (((pairRows.drop 40).drop 40).take 40).all q118_0 = true := by decide +kernel
theorem step118_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q118_0 = true := by decide +kernel
theorem double118_0 : fast roots z118.1 z118.2 d118_0 k118_0 2 = true := by
  change pairRows.all q118_0 = true
  apply joinRows 40 step118_0_0
  apply joinRows 40 step118_0_1
  apply joinRows 40 step118_0_2
  exact step118_0_3
theorem checked118_0 : check roots z118.1 z118.2 d118_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table118_0 single118_0 double118_0
theorem pass118 : certify roots z118.1 z118.2 d118_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked118_0,Bool.and_self]
  · decide +kernel
theorem ready118 : ready (base roots) (OddTwo.Small.colour z118.1) z118.2 := word lab tri pass118
def z119 : ℕ × Shade := ((recBits% 11 0x721d2190504a08c0a81101602382702e011121142082904a0528450089109210300510a110c210308600a2128230450640c01402604a0900a00f), 3)
def d119_0 : Data := ⟨![[(1, 7), (6, 8), (7, 0), (0, 4), (5, 2)], [(8, 0), (3, 8), (1, 2), (6, 1), (4, 7)], [(8, 1), (4, 0), (2, 7), (7, 5), (5, 8)], [(7, 1), (6, 6), (3, 0), (2, 8), (8, 7)]], ![[[3], [65], [129]], [[10]], [[48], [12, 48]], [[260], [10, 260], [136, 260]]]⟩
def k119_0 : Cache := ![(recBits% 11 0xda2b436828c517a2d4568a50ea1b43285d09a0f41a82aac552aa14c29752aa514728d516a1942994326648c81582ac550a714d298524a28f31e43c4780cb194324640a714c2943e07b0f41e43c0670cc1943205e0b816c2c8570ac1542003f07c0f41e03606a0d01983105e0b80e81b03406409811),(recBits% 11 0x6d25a3b456868c517a2d4568750da1742684507a0cab155aaa550a614ba9652aa514728d516a2944a8850ca14c9191320560ab1552a8538a594a29251ca30f21e23c0660cb194320548a814e2985287b0f41e0338650c81742d85a0b015c2b0550800fc1f03c06c0c81802f05a0740d81a03204c0900f),(recBits% 11 0x6d1da2b434628bd15a1d43285d09a1141e832ac554aa55429852aa514728c516a2944a8750ca14ca192320560ab9552a8538a694c296528a494828e514798f2196328648c814e2985287c0f61e83c0680ce1902f05d0b81682c8580ae1542003d0780d81a8340660c41802e05a0740e01a0240440800f),(recBits% 11 0x6d1da2b436828b514a1b43285d0aa1141e83505558aad54a9852ca554728d518a254428750c650c9992320560ab15429c534a614a292520a28f41e63c8788cc196320548a814e2985287c0f61e43c0680cc1943205e0ba1702d85a0b21602b8550800f41e03606a0cc1802e05a0740d81a0260440800f)]
theorem table119_0 : correct roots z119.1 d119_0 k119_0 = true := by decide +kernel
theorem single119_0 : fast roots z119.1 z119.2 d119_0 k119_0 1 = true := by decide +kernel
def q119_0 := quick z119.1 z119.2 d119_0 k119_0 2
theorem step119_0_0 : (pairRows.take 40).all q119_0 = true := by decide +kernel
theorem step119_0_1 : ((pairRows.drop 40).take 40).all q119_0 = true := by decide +kernel
theorem step119_0_2 : (((pairRows.drop 40).drop 40).take 40).all q119_0 = true := by decide +kernel
theorem step119_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q119_0 = true := by decide +kernel
theorem double119_0 : fast roots z119.1 z119.2 d119_0 k119_0 2 = true := by
  change pairRows.all q119_0 = true
  apply joinRows 40 step119_0_0
  apply joinRows 40 step119_0_1
  apply joinRows 40 step119_0_2
  exact step119_0_3
theorem checked119_0 : check roots z119.1 z119.2 d119_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table119_0 single119_0 double119_0
theorem pass119 : certify roots z119.1 z119.2 d119_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked119_0,Bool.and_self]
  · decide +kernel
theorem ready119 : ready (base roots) (OddTwo.Small.colour z119.1) z119.2 := word lab tri pass119
def batch : Palette := [z116, z117, z118, z119]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready116
  · exact ready117
  · exact ready118
  · exact ready119
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B116

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B120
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

def z120 : ℕ × Shade := ((recBits% 11 0x1c859064141282304204c0770688910211414810a11402224408410620a410600a1134260428840c418430052092120228300560980b015), 1)
def d120_0 : Data := ⟨![[(3, 3), (7, 7), (5, 0), (4, 8), (6, 6)], [(5, 7), (6, 4), (7, 3), (2, 0), (1, 6)], [(6, 2), (3, 6), (0, 5), (8, 3), (4, 0)], [(2, 8), (8, 5), (5, 6), (1, 7), (7, 0)]], ![[[24]], [[68], [130], [130, 260]], [[17], [80]], [[260]]]⟩
def k120_0 : Cache := ![(recBits% 11 0x6d25a3b436828c517a2d4528750da1942e85509a0f41a82aac556aa94c29752ca514728d518a2944a8850ea14c919132055cab15529a530a594a29051ca28f41e23c0660cb1922a4540a60f81e8340660ca1902f05c0b61642b8560aa1001f83e07a0d81a0330620c01782e03806c0d0190260480800f),(recBits% 11 0x1b4968ed1518a2d45686d0ca1742a84d08a0f41a82aac556aa55429852aa5146a8a512a214328532864cc91902b0550a694c294524a41471e83cc790f119832c650c91522a05307c0f61e83c8680cc1902e85b0b41642c0570ac1542003e07a0f01a8340660c81883005e0b40d81a0320440800f),(recBits% 11 0xda4b45686d0518a2d4568a50ea1942e84d06a0aab155aa8530a5d4b29551ca354628b514a254428650a64cc89582ac554a714d29852ca494828c3cc790f11e0330658ca1522985287b0f41e0338660ca1902e05b0b41602b04007e0f81e03606a0d0190310600b40e81c0320480800f),(recBits% 11 0x3692d1da0a3145a8750ca1542684507556aa95429752ca554628b514a2143a8650a650c9992320560ab9562aa538a614b294524a394628a3d0798f11e0330658c91902a4540a614a1f03d0790f01a0338660ca1782e05b0b41642c0570ac1542003f07c0f41b0340660c41802f05c0b40e81c0340440800f)]
theorem table120_0 : correct roots z120.1 d120_0 k120_0 = true := by decide +kernel
theorem single120_0 : fast roots z120.1 z120.2 d120_0 k120_0 1 = true := by decide +kernel
def q120_0 := quick z120.1 z120.2 d120_0 k120_0 2
theorem step120_0_0 : (pairRows.take 40).all q120_0 = true := by decide +kernel
theorem step120_0_1 : ((pairRows.drop 40).take 40).all q120_0 = true := by decide +kernel
theorem step120_0_2 : (((pairRows.drop 40).drop 40).take 40).all q120_0 = true := by decide +kernel
theorem step120_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q120_0 = true := by decide +kernel
theorem double120_0 : fast roots z120.1 z120.2 d120_0 k120_0 2 = true := by
  change pairRows.all q120_0 = true
  apply joinRows 40 step120_0_0
  apply joinRows 40 step120_0_1
  apply joinRows 40 step120_0_2
  exact step120_0_3
theorem checked120_0 : check roots z120.1 z120.2 d120_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table120_0 single120_0 double120_0
theorem pass120 : certify roots z120.1 z120.2 d120_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked120_0,Bool.and_self]
  · decide +kernel
theorem ready120 : ready (base roots) (OddTwo.Small.colour z120.1) z120.2 := word lab tri pass120
def z121 : ℕ × Shade := ((recBits% 11 0xe42c8390290d2090104605406808e051021242082904a0540850089111214424841061843045109b0c2144280470540a01302502c0540a00c), 1)
def d121_0 : Data := ⟨![[(8, 0), (3, 8), (4, 5), (7, 4), (5, 3)], [(5, 7), (1, 2), (6, 8), (7, 0), (4, 4)], [(3, 7), (8, 6), (0, 2), (6, 5), (7, 8)], [(6, 0), (1, 3), (2, 4), (8, 8), (5, 5)]], ![[[40], [18, 40], [40, 257]], [[18], [66]], [[9], [257], [9, 132]], [[258], [33, 258]]]⟩
def k121_0 : Cache := ![(recBits% 11 0x1b4768ad0d18a2f45a8ad0ea1942e84d08a0cab1552a8530a554a28e518a2d4528750ca14ca193322640ac1572ac554aa14e29a530a594a29251ca31451e63c4780ca1902a0538a60f81ec3c0670ca1902f05d0b61642c0550800fc1f03606a0c81883005e0b40e81c0360680c8130240440800f),(recBits% 11 0xda4b4768ad0d18a2f45a8a50da1942a84d08a0f41a82aac554aa55429852ca554a28e518a2944a8750ca14c9991320560ab9552a8538a694828c514798f21e232c650c915229c5307b0f41e0338660ca1902e05a0b01582a84007c0f41e03606a0d0190310600bc1702d03a0700d81a0260480880f),(recBits% 11 0x6d25a3b456828c517a2943a86d0ca1542682aab554aa54b295528a354628a510a1942994324644c81582ac550a714c296524a31451e83cc790f019832c650c91522a0530a50f81ec3c8680ce198328640bc1742e05b0b41602b0550800fc1f03d06c0d0198310600740e01a0260480800f),(recBits% 11 0x1b45686d0518a2b4528750aa0f41a82aac556aa954aa852ea554a28e51aa3145289510a1d42994326648c89582ae554a714d298524a41461e63c8788f0196324640a814e2983e07b0f41e43c0680ce1902f05d0b81642b8560aa1001f83d06a0d0190310600bc1702d03a0700d0190260480880f)]
theorem table121_0 : correct roots z121.1 d121_0 k121_0 = true := by decide +kernel
theorem single121_0 : fast roots z121.1 z121.2 d121_0 k121_0 1 = true := by decide +kernel
def q121_0 := quick z121.1 z121.2 d121_0 k121_0 2
theorem step121_0_0 : (pairRows.take 40).all q121_0 = true := by decide +kernel
theorem step121_0_1 : ((pairRows.drop 40).take 40).all q121_0 = true := by decide +kernel
theorem step121_0_2 : (((pairRows.drop 40).drop 40).take 40).all q121_0 = true := by decide +kernel
theorem step121_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q121_0 = true := by decide +kernel
theorem double121_0 : fast roots z121.1 z121.2 d121_0 k121_0 2 = true := by
  change pairRows.all q121_0 = true
  apply joinRows 40 step121_0_0
  apply joinRows 40 step121_0_1
  apply joinRows 40 step121_0_2
  exact step121_0_3
theorem checked121_0 : check roots z121.1 z121.2 d121_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table121_0 single121_0 double121_0
theorem pass121 : certify roots z121.1 z121.2 d121_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked121_0,Bool.and_self]
  · decide +kernel
theorem ready121 : ready (base roots) (OddTwo.Small.colour z121.1) z121.2 := word lab tri pass121
def z122 : ℕ × Shade := ((recBits% 11 0x390b20e4090104a0540980ee09c022242284104a042845048890a20c414820c11422804d88610a18c280460640c41402502c0500680c), 1)
def d122_0 : Data := ⟨![[(8, 3), (2, 7), (7, 0), (4, 5), (6, 8)], [(5, 0), (8, 5), (3, 7), (7, 6), (4, 3)], [(2, 0), (8, 2), (5, 4), (3, 5), (1, 7)], [(6, 3), (7, 8), (1, 5), (0, 0), (5, 7)]], ![[[132], [24, 132], [80, 132]], [[40], [40, 258]], [[260]], [[3], [65], [65, 130]]]⟩
def k122_0 : Cache := ![(recBits% 11 0x1b4968ed15a1a3145e8b50ea1b43285d08a0f419562ab552aa14c29751ca3545a8a512a2143285324644c81572ac550a694c296528a414728a3d0790f11e0330658ca1922a4540a714c2943d0790f01a0330640bc16c2d0590ae1582a84007e0f81e03606a0d0198320620c01782e05a0740d81902604808810),(recBits% 11 0x6d25a3b454628bd16a2943a8650aa1342283d05558aa55429652aa514728c516a2944a8750ca14c9191320560ab9562aa550a714d29852ca5149290518a28f31e43c4658c915229c5307b0f21e0338660ca1902e85c0b61602b8560aa1001e83c06c0d4198320620c01702d03a0700d8190240440800f),(recBits% 11 0x3692d1da0a3145e86d0ca1542684507a0aab154aa8530a5d4b29551aa3145289510a1d4328532864cc9191320560ab95629a52ca514828e518a28f41e63c0660c91902a4540a614a1f03d0790f01a0338660ca1742e05b0b21602b0550800f81e8340660c81882f05a0740d81a0240440800f),(recBits% 11 0x6d1da2b436828c517a2d4568a50ea1b42e85509a0f415562ab554aa14c29752ca3946a8a512a1d42994326648c89582ae558aa94e29a52ca39461e63c8788f0196328648a714c2943e07b0f41e0340670cc1943205e0b61682c8570ac1542003f07c0f41e03606a0cc1903105e0b81681d03406409810)]
theorem table122_0 : correct roots z122.1 d122_0 k122_0 = true := by decide +kernel
theorem single122_0 : fast roots z122.1 z122.2 d122_0 k122_0 1 = true := by decide +kernel
def q122_0 := quick z122.1 z122.2 d122_0 k122_0 2
theorem step122_0_0 : (pairRows.take 40).all q122_0 = true := by decide +kernel
theorem step122_0_1 : ((pairRows.drop 40).take 40).all q122_0 = true := by decide +kernel
theorem step122_0_2 : (((pairRows.drop 40).drop 40).take 40).all q122_0 = true := by decide +kernel
theorem step122_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q122_0 = true := by decide +kernel
theorem double122_0 : fast roots z122.1 z122.2 d122_0 k122_0 2 = true := by
  change pairRows.all q122_0 = true
  apply joinRows 40 step122_0_0
  apply joinRows 40 step122_0_1
  apply joinRows 40 step122_0_2
  exact step122_0_3
theorem checked122_0 : check roots z122.1 z122.2 d122_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table122_0 single122_0 double122_0
theorem pass122 : certify roots z122.1 z122.2 d122_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked122_0,Bool.and_self]
  · decide +kernel
theorem ready122 : ready (base roots) (OddTwo.Small.colour z122.1) z122.2 := word lab tri pass122
def z123 : ℕ × Shade := ((recBits% 11 0xe42c8120609c0880d0160238244488510211408508a09122224408510820a410618a0132260430850c214025049090118190300540a41380d), 1)
def d123_0 : Data := ⟨![[(7, 8), (0, 5), (8, 3), (2, 4), (5, 0)], [(6, 8), (2, 6), (7, 3), (3, 4), (5, 5)], [(4, 3), (1, 8), (8, 4), (6, 2), (7, 6)], [(8, 6), (4, 0), (5, 7), (3, 3), (1, 4)]], ![[[5], [260], [33, 260]], [[12], [12, 65]], [[80], [80, 260]], [[10], [18], [10, 48]]]⟩
def k123_0 : Cache := ![(recBits% 11 0xda3b436828c515a1d43685d0aa1342282aac556aa954a9852ca5546a8c516a254428732864cc9191320560ab1552a8538a694c294524a41451e63c8788cb194324640a814e2943e07b0f41e43c0680cc1943205e0ba1702d85a0b215c2a84007c0f01b0350680cc190310600bc0d8190260480880f),(recBits% 11 0x6d1da2b436828c517a2d43a86d0ca1742a84d08a0f41a82aac552aa14c297528a3946a8b514a254428650a650c99922b055cab14d29852ca494828c3cc790f1194324640a814e2943e07a0f21e0340670cc1902f05d0b816c2d0590ae1582a83e0780d81a0320620bc1701d03806c0c8130240440800f),(recBits% 11 0x1b49686d0518a2f4528750da1542684506a0aaad552a9550a594aa9451aa314528850ea1942992322560ab1552a8538a614a29251ca30f41e63c8660cb194324640a814e2985287c0f41e4340670cc1942f05d0b81642c0560800fc1f03d0780d41a0320620c01782d03a0700d81a03204c0880f),(recBits% 11 0x3692d1da1a3145e8b515a1b43285d09a11419562a9550a614ba9652aa5146a8c514a254428750ca14ca193324560ab9552a8534a614b294524a394628a3d0798f0198324640a91502983e07a0f01a0338660c81742d0580ae1542003e07a0f01a0330620bc1702d03a0700d8190240440800f)]
theorem table123_0 : correct roots z123.1 d123_0 k123_0 = true := by decide +kernel
theorem single123_0 : fast roots z123.1 z123.2 d123_0 k123_0 1 = true := by decide +kernel
def q123_0 := quick z123.1 z123.2 d123_0 k123_0 2
theorem step123_0_0 : (pairRows.take 40).all q123_0 = true := by decide +kernel
theorem step123_0_1 : ((pairRows.drop 40).take 40).all q123_0 = true := by decide +kernel
theorem step123_0_2 : (((pairRows.drop 40).drop 40).take 40).all q123_0 = true := by decide +kernel
theorem step123_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q123_0 = true := by decide +kernel
theorem double123_0 : fast roots z123.1 z123.2 d123_0 k123_0 2 = true := by
  change pairRows.all q123_0 = true
  apply joinRows 40 step123_0_0
  apply joinRows 40 step123_0_1
  apply joinRows 40 step123_0_2
  exact step123_0_3
theorem checked123_0 : check roots z123.1 z123.2 d123_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table123_0 single123_0 double123_0
theorem pass123 : certify roots z123.1 z123.2 d123_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked123_0,Bool.and_self]
  · decide +kernel
theorem ready123 : ready (base roots) (OddTwo.Small.colour z123.1) z123.2 := word lab tri pass123
def batch : Palette := [z120, z121, z122, z123]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready120
  · exact ready121
  · exact ready122
  · exact ready123
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B120

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B124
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

def z124 : ℕ × Shade := ((recBits% 11 0x721d228230420540981101a02b827028410520840a810a114021242083105208308608c0140264430840c2180290510880c8188300560940b80e), 0)
def d124_0 : Data := ⟨![[(8, 2), (7, 4), (3, 5), (5, 3), (1, 1)], [(5, 4), (7, 2), (8, 5), (3, 6), (6, 1)], [(5, 8), (6, 2), (2, 5), (4, 4), (7, 7)], [(4, 2), (6, 8), (8, 1), (1, 6), (2, 4)]], ![[[40], [130], [130, 260]], [[40], [40, 130]], [[48], [80]], [[20]]]⟩
def k124_0 : Cache := ![(recBits% 11 0x1b4968ad0d18a2d45686d0ca1742684507a0cab155aa852ea594a28d514a2543a8532864cc89902b055cab1552a8530a594a292520a394628a3d0790f11e0324640a914c2943e0790f01a0338660ca1902e85c0b61682c0570ac1542003f07a0f01a8330640c41802e03a0700d81a0320480880f),(recBits% 11 0x1b4968ed0d18a2f4568a50ea1b42e85509a0d415562aa550a5d4b29451ca3545289510a1d42993322640ab9562aa550a694c296528a414728c5147a0f31e43c4650c91522a05307c0f41e43c0680cc1943205e0ba1702d85a0b015c2b0550800f81e83c06c0d0198320620bc1681d03806c0d01902604808810),(recBits% 11 0xda4b4768ad0d18a2f4568a50da1942e85509a1141e83505556aa954aa852ea554a28d516a294428750ca14ca1902b055caa14e29a530a514828e514790f119832c650c91522a05307c0f41e43c0680ca1902f05c0b61682c8570ac1541f83d0780d81a8340660c41802f05a0740e01a0260440800f),(recBits% 11 0xda4b47686d0517a2b4528750ba1542683505558aad552a9550a5d4aa9451ca3145a8a512a2143a8650a650c99922ae558aa14e298528a494828e5147a0f31e43c4660cb192320548a814e2985287c0f61e83c8660ca1782e05b0b21602b03f07c0f41e0360680c81883005e0b80e01b0320440800f)]
theorem table124_0 : correct roots z124.1 d124_0 k124_0 = true := by decide +kernel
theorem single124_0 : fast roots z124.1 z124.2 d124_0 k124_0 1 = true := by decide +kernel
def q124_0 := quick z124.1 z124.2 d124_0 k124_0 2
theorem step124_0_0 : (pairRows.take 40).all q124_0 = true := by decide +kernel
theorem step124_0_1 : ((pairRows.drop 40).take 40).all q124_0 = true := by decide +kernel
theorem step124_0_2 : (((pairRows.drop 40).drop 40).take 40).all q124_0 = true := by decide +kernel
theorem step124_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q124_0 = true := by decide +kernel
theorem double124_0 : fast roots z124.1 z124.2 d124_0 k124_0 2 = true := by
  change pairRows.all q124_0 = true
  apply joinRows 40 step124_0_0
  apply joinRows 40 step124_0_1
  apply joinRows 40 step124_0_2
  exact step124_0_3
theorem checked124_0 : check roots z124.1 z124.2 d124_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table124_0 single124_0 double124_0
theorem pass124 : certify roots z124.1 z124.2 d124_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked124_0,Bool.and_self]
  · decide +kernel
theorem ready124 : ready (base roots) (OddTwo.Small.colour z124.1) z124.2 := word lab tri pass124
def z125 : ℕ × Shade := ((recBits% 11 0x3486904838250460840a80ae011122042282d02a042824488890a21242083104184304600a1134260430620c21482484808e0cc130250480500700d), 2)
def d125_0 : Data := ⟨![[(3, 4), (8, 1), (7, 7), (6, 8), (0, 0)], [(6, 4), (3, 1), (8, 6), (5, 0), (2, 3)], [(2, 0), (7, 6), (4, 1), (5, 3), (8, 5)], [(6, 0), (4, 5), (7, 4), (5, 6), (1, 1)]], ![[[9], [9, 288]], [[68], [10, 68]], [], []]⟩
def k125_0 : Cache := ![(recBits% 11 0xda4b456828c517a2943a86d0ca1141e82aac556aa54c29752aa514728b514a2143285328648c89902b0558aa95429c52ca514728c5147a0f31e23c0660cb194324540a714c1f03d87a0f21a0338660ca1782e85c0b61682b8560aa1001f03d06a0d01983005c0700d8190240440800f),(recBits% 11 0x6d25a1b4145e8ad14a1d43685d09a1141a82aac556aa95429752ca554a28e51aa3145a8a510a1d4328532864cc91912ae554a714d29852ca494828e5187a0f21e23c0660ca1902a4538a60f81ec3c0670cc1942e85c0b61682c8580ae1582a83f07c0f01b0340640c41802f05a0700d8190260480800f),(recBits% 11 0x368ad0da0a2f45a8ad0da1942e85508a0f41a82aab554aa14c29752ca3946a8c514a2543a8532864cc89902b055cab14e29a530a594a29051ca31451e83c4780cc194324640a914e2985287c0f61e0340670ca1782d85a0b21602b0550800fc1f03d06c0d41a0330620c01782e05a0740e01a0260480880f),(recBits% 11 0x6d25a2b436828c517a2d4568a50da1742a84d08a0f41a82aac556aa14c29752aa5146a8b514a254428650a650c99922b0558aa94d29852ca494828e3d0790f0198328648c81522985287c0f41e0340670c81742e05a0b21602b8550800fc1f03d0780d41a0330620c01782e05a0700d81a0320440800f)]
theorem table125_0 : correct roots z125.1 d125_0 k125_0 = true := by decide +kernel
theorem single125_0 : fast roots z125.1 z125.2 d125_0 k125_0 1 = true := by decide +kernel
def q125_0 := quick z125.1 z125.2 d125_0 k125_0 2
theorem step125_0_0 : (pairRows.take 40).all q125_0 = true := by decide +kernel
theorem step125_0_1 : ((pairRows.drop 40).take 40).all q125_0 = true := by decide +kernel
theorem step125_0_2 : (((pairRows.drop 40).drop 40).take 40).all q125_0 = true := by decide +kernel
theorem step125_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q125_0 = true := by decide +kernel
theorem double125_0 : fast roots z125.1 z125.2 d125_0 k125_0 2 = true := by
  change pairRows.all q125_0 = true
  apply joinRows 40 step125_0_0
  apply joinRows 40 step125_0_1
  apply joinRows 40 step125_0_2
  exact step125_0_3
theorem checked125_0 : check roots z125.1 z125.2 d125_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table125_0 single125_0 double125_0
theorem pass125 : certify roots z125.1 z125.2 d125_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked125_0,Bool.and_self]
  · decide +kernel
theorem ready125 : ready (base roots) (OddTwo.Small.colour z125.1) z125.2 := word lab tri pass125
def z126 : ℕ × Shade := ((recBits% 11 0x390b20e409032020840a81301a023814408450820a410818a11402244448810820e308510a1136210308520a2124240320600a81282402a0380680c), 1)
def d126_0 : Data := ⟨![[(1, 2), (7, 8), (2, 4), (5, 0), (6, 6)], [(7, 0), (6, 4), (8, 2), (4, 8), (5, 5)], [(1, 0), (8, 8), (6, 3), (7, 6), (3, 7)], [(0, 6), (2, 0), (5, 7), (3, 8), (8, 4)]], ![[], [[48], [80]], [[258], [9, 258], [68, 258]], [[40]]]⟩
def k126_0 : Cache := ![(recBits% 11 0x6d25a2b436828c517a2b45286d0ca1742684507a0d415562ab554aa14c297528a3946a8c512a2142993324644c81572aa550a694c296520a39451e83c4780ca192320548a714c2943e07b0f41e4338650c81782e85c0b61642b8560aa1001f83d0780d81a8330620c01782e05a0740e01a02604808810),(recBits% 11 0x368ed0da0a3145e8ad14a1d43685d0aa1141a82aac556aa954a9852ea594aa8d518a2d44a8850e648c81582ae558aa14e29a530a514928e514790f0196328648c815029c530a50f81e43c0680cc1943205e0b816c2d0590ae1581f83e07a0f01b0350680c81883005e0b81681d0380680c8130240440800f),(recBits% 11 0xda4b476828c517a2d4528750ca1342283d05554aa55429852aa514728c516a2543a8650a650c999132055caa95429c534a59492905147a0f31e43c4780ca192320548a814e2985287b0f41e43c0680cc1943205e0ba16c2c8580ae1581f83e07a0f01a8340660c01702d03a0700d81a03204808810),(recBits% 11 0x6d1da1b4145e8b514a1b43285d08a0f419562aa552aa14c29752ca514728d518a2d4528850ea18ca193324644c81582ae550a714d29852ca514928e518798f11e0330648a91502983e07a0f21e0340670cc1782e85c0b61682c8580ae1001f03c0680cc1903105e0b80e81c03604c09010)]
theorem table126_0 : correct roots z126.1 d126_0 k126_0 = true := by decide +kernel
theorem single126_0 : fast roots z126.1 z126.2 d126_0 k126_0 1 = true := by decide +kernel
def q126_0 := quick z126.1 z126.2 d126_0 k126_0 2
theorem step126_0_0 : (pairRows.take 40).all q126_0 = true := by decide +kernel
theorem step126_0_1 : ((pairRows.drop 40).take 40).all q126_0 = true := by decide +kernel
theorem step126_0_2 : (((pairRows.drop 40).drop 40).take 40).all q126_0 = true := by decide +kernel
theorem step126_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q126_0 = true := by decide +kernel
theorem double126_0 : fast roots z126.1 z126.2 d126_0 k126_0 2 = true := by
  change pairRows.all q126_0 = true
  apply joinRows 40 step126_0_0
  apply joinRows 40 step126_0_1
  apply joinRows 40 step126_0_2
  exact step126_0_3
theorem checked126_0 : check roots z126.1 z126.2 d126_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table126_0 single126_0 double126_0
theorem pass126 : certify roots z126.1 z126.2 d126_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked126_0,Bool.and_self]
  · decide +kernel
theorem ready126 : ready (base roots) (OddTwo.Small.colour z126.1) z126.2 := word lab tri pass126
def z127 : ℕ × Shade := ((recBits% 11 0x1a4548641c1081302203405808e051021242282902a042825008910b1802845009a13021831053094124240460880c81883004e0540700d), 3)
def d127_0 : Data := ⟨![[(1, 2), (6, 5), (5, 7), (0, 1), (2, 0)], [(7, 5), (5, 6), (6, 7), (1, 1), (8, 2)], [(5, 0), (7, 7), (4, 6), (3, 2), (8, 5)], [(6, 1), (3, 5), (8, 4), (7, 8), (4, 2)]], ![[[5], [65], [18, 65]], [], [], [[24], [136], [24, 66]]]⟩
def k127_0 : Cache := ![(recBits% 11 0x6d25a3b436828b515a2943a86d0ca1742683505558aa954aa852ea594aa9451ca354628b512a1d4328532864cc91902ae558aa14e29a530a39451e83c4780cc196324640a914c2943e07b0f41e43c0670cc1943205e0ba16c2c8570aa0fc1e83c06a0d01983105e0b81681b03404c08810),(recBits% 11 0x1b4768ad0516a2b4528650ba1542283505558aa954a9852ea594728c516a254428750c650c9991320560ab9552a8538a594a292520a31451e83c8780cc196328640a915029c5287c0f61e83c8780d019c330650c81782d85a0b21602b8560800fc1e83c06c0d0198320620c01782e05a0700d81a03204c0880f),(recBits% 11 0x368ed15a1a2f45a8ad14a1b43285d0aa1141e82aac554aa14c297528a3946a8c514a254428750a650c9991320560ab9562aa550a714d29852ca514929051ca30f41e63c4660ca1922a4540a714c1f03c8780d019c328640bc1742d0580ac1542003e0780d81a0330620bc1702d03a06c0d0190260480800f),(recBits% 11 0x3692d0da0a3145e8ad0ea1b42e85509a1141a82aac554a614b295528a3945a8a512a1d43285326648c89582ae554a714c296524a414728c3cc790f119832c650c81522a0530a50f61e0330650c81742e05b0b41602b8550800fc1f03c06c0d41a0320620bc1681c0360680c8130240440800f)]
theorem table127_0 : correct roots z127.1 d127_0 k127_0 = true := by decide +kernel
theorem single127_0 : fast roots z127.1 z127.2 d127_0 k127_0 1 = true := by decide +kernel
def q127_0 := quick z127.1 z127.2 d127_0 k127_0 2
theorem step127_0_0 : (pairRows.take 40).all q127_0 = true := by decide +kernel
theorem step127_0_1 : ((pairRows.drop 40).take 40).all q127_0 = true := by decide +kernel
theorem step127_0_2 : (((pairRows.drop 40).drop 40).take 40).all q127_0 = true := by decide +kernel
theorem step127_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q127_0 = true := by decide +kernel
theorem double127_0 : fast roots z127.1 z127.2 d127_0 k127_0 2 = true := by
  change pairRows.all q127_0 = true
  apply joinRows 40 step127_0_0
  apply joinRows 40 step127_0_1
  apply joinRows 40 step127_0_2
  exact step127_0_3
theorem checked127_0 : check roots z127.1 z127.2 d127_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table127_0 single127_0 double127_0
theorem pass127 : certify roots z127.1 z127.2 d127_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked127_0,Bool.and_self]
  · decide +kernel
theorem ready127 : ready (base roots) (OddTwo.Small.colour z127.1) z127.2 := word lab tri pass127
def batch : Palette := [z124, z125, z126, z127]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready124
  · exact ready125
  · exact ready126
  · exact ready127
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B124
