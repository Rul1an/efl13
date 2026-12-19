module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B32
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

def z32 : ℕ × Shade := ((recBits% 11 0x1c859029148290302a04c0880ee05c022244284103112220420828c21823004c8840c014c2504908a110188300560981282402c0540700c), 0)
def d32_0 : Data := ⟨![[(6, 8), (2, 4), (5, 5), (8, 1), (3, 2)], [(8, 3), (7, 2), (2, 7), (4, 4), (3, 5)], [(5, 4), (4, 2), (7, 8), (6, 7), (1, 3)], [(7, 7), (1, 4), (6, 6), (5, 8), (8, 2)]], ![[[68], [24, 68]], [[12], [12, 129]], [[48], [10, 48]], [[258], [288], [129, 288]]]⟩
def k32_0 : Cache := ![(recBits% 11 0xda4b436828c516a2943a8650ba1542683d06556aa954aa8530a594a28e51aa3145a8a512a2143a8532864cc91912b055ca714c296520a39461e83cc788f0196324640a914c2943d0790f01a0338660bc1742e05b0b41642c0570ac1541f83e0780d41a0330600bc1702d03a0700d8190260480800f),(recBits% 11 0xda4b4768ad0d18a2f4568750da1742684507a0caad552a8530a5d4a28e51aa314528950ea14ca192322640ab9552a8538a694c296528a494828e5147a0f11e032c650c91902a4540a714c2943d0790f01a0328640bc1702d85a0b215c2b03f07a0d41a0330640c01702d03a0700d0190240440800f),(recBits% 11 0x6d25a3b456868c517a2d4568a50ca1742a84d08a0d415562ab552aa14c29752aa5146a8b514a2544286328648c81582ac554aa14c296528a494728a3d0790cc196328648a915029c5307c0f61e83c0680ce1902e85c0b41602b85507e0f81e83c06a0cc1903105e0b81681d03806c0d0190240440800f),(recBits% 11 0x6d0da0a2f45a8ad14a1b43283d06a0aab155aa9530a5d4b29551ca3546289510a1cca193322640ac1572aa550a714d294520a31451e83c8788cc194324640a914e2985287c0f61e83c8780d0198328640bc1742d0590b015c2b0550800fc1f03d0780d81a0320620c01782e03a0700d0190260480880f)]
theorem table32_0 : correct roots z32.1 d32_0 k32_0 = true := by decide +kernel
theorem single32_0 : fast roots z32.1 z32.2 d32_0 k32_0 1 = true := by decide +kernel
def q32_0 := quick z32.1 z32.2 d32_0 k32_0 2
theorem step32_0_0 : (pairRows.take 40).all q32_0 = true := by decide +kernel
theorem step32_0_1 : ((pairRows.drop 40).take 40).all q32_0 = true := by decide +kernel
theorem step32_0_2 : (((pairRows.drop 40).drop 40).take 40).all q32_0 = true := by decide +kernel
theorem step32_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q32_0 = true := by decide +kernel
theorem double32_0 : fast roots z32.1 z32.2 d32_0 k32_0 2 = true := by
  change pairRows.all q32_0 = true
  apply joinRows 40 step32_0_0
  apply joinRows 40 step32_0_1
  apply joinRows 40 step32_0_2
  exact step32_0_3
theorem checked32_0 : check roots z32.1 z32.2 d32_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table32_0 single32_0 double32_0
theorem pass32 : certify roots z32.1 z32.2 d32_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked32_0,Bool.and_self]
  · decide +kernel
theorem ready32 : ready (base roots) (OddTwo.Small.colour z32.1) z32.2 := word lab tri pass32
def z33 : ℕ × Shade := ((recBits% 11 0x390291521a4120a04c0880ee09c0a2142284103205408508899081823004d09810a18c2884a092120230440600a8148250480580a80e), 0)
def d33_0 : Data := ⟨![[(4, 6), (7, 4), (8, 5), (6, 2), (2, 7)], [(3, 5), (1, 8), (2, 4), (5, 7), (8, 2)], [(5, 8), (0, 1), (6, 3), (3, 4), (7, 5)], [(6, 5), (5, 1), (8, 6), (1, 2), (7, 8)]], ![[[20], [80], [20, 288]], [[288], [10, 288], [24, 288]], [[9]], [[66], [66, 257]]]⟩
def k33_0 : Cache := ![(recBits% 11 0xda4b476828bd15a2943a86d0ba1542684506a0aab1552a852ea594a28e51aa314528850ea14ca1922ac554aa14e29852ca514928e518a28f41e63c8788cc196328648c815229c530a50f81ec3d0790cc1942e85c0b61642c05607e0f81e83c06c0d41a0330620c01782e05a0700d81a0260480880f),(recBits% 11 0x6d0da0a2f4568a50da1942a84507a0aaad552a9530a5d4aa9451ca354628a512a1d4328532864cc89902b055caa14e29a530a514929051ca31451e83c8788f0198328648a714c2943e07b0f419c328640bc1702d0590b015c2b04007e0f41b0350680c41802f05c0740e01a03204c0900f),(recBits% 11 0xda4b456868c517a2d4568a50ea1b42e85509a1141d552a9550a5d4aa9451aa3145a8a510a1d42994322640ac1572aa538a694a292520a28f41e63c4660ca1922a4540a70f81e83c8680ce198328640bc1742e05b0b41602b8550800f81e0360680cc1903105a0740e01b03204c0880f),(recBits% 11 0x3692d1da0a3145e8ad14a1d42e85508a0d415552a9550a5d4b295528a3145a8a510a1d4328532864cc91912ae558aa94e298524a414728c3d0798f21e0330658ca1902a4538a50f61e83c8780d0198328640bc1702d85a0b21602b8560800fc1f03c06c0cc190310600bc1702d03a0700d0190260440800f)]
theorem table33_0 : correct roots z33.1 d33_0 k33_0 = true := by decide +kernel
theorem single33_0 : fast roots z33.1 z33.2 d33_0 k33_0 1 = true := by decide +kernel
def q33_0 := quick z33.1 z33.2 d33_0 k33_0 2
theorem step33_0_0 : (pairRows.take 40).all q33_0 = true := by decide +kernel
theorem step33_0_1 : ((pairRows.drop 40).take 40).all q33_0 = true := by decide +kernel
theorem step33_0_2 : (((pairRows.drop 40).drop 40).take 40).all q33_0 = true := by decide +kernel
theorem step33_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q33_0 = true := by decide +kernel
theorem double33_0 : fast roots z33.1 z33.2 d33_0 k33_0 2 = true := by
  change pairRows.all q33_0 = true
  apply joinRows 40 step33_0_0
  apply joinRows 40 step33_0_1
  apply joinRows 40 step33_0_2
  exact step33_0_3
theorem checked33_0 : check roots z33.1 z33.2 d33_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table33_0 single33_0 double33_0
theorem pass33 : certify roots z33.1 z33.2 d33_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked33_0,Bool.and_self]
  · decide +kernel
theorem ready33 : ready (base roots) (OddTwo.Small.colour z33.1) z33.2 := word lab tri pass33
def z34 : ℕ × Shade := ((recBits% 11 0x721641a4548240c8082302e0338242082502a04282424841071462684c89810c21430053094120230450880c41802a04a0580a00c), 2)
def d34_0 : Data := ⟨![[(6, 7), (7, 8), (0, 0), (1, 6), (5, 1)], [(4, 3), (8, 1), (3, 7), (6, 6), (7, 5)], [(6, 1), (1, 0), (2, 4), (8, 7), (3, 6)], [(7, 7), (2, 6), (5, 5), (8, 0), (4, 4)]], ![[[3], [33], [65]], [[24]], [[10], [68]], [[48], [48, 132]]]⟩
def k34_0 : Cache := ![(recBits% 11 0x6d1da2b436828c517a2d4568a50ea1942a84d08a0d415562ab550a5d4b29451ca3145289510a14ca193324644ac1572aa538a614b292520798f11e032c650c814c2943d87a0f21e0340670cc1902f05c0b61682c8580ac1001f83e07a0f01b0340660c81883005c0b40e81c0340640800f),(recBits% 11 0xda4b4768a8c517a2d4528750da1942a84d08a0f41555aa9550a5d4b29451aa3145a8a510a1d43194324644ac1562aa550a714c296524a394628a3d0798f21e2330658c91902a4538a614a1f03d8680ce1983285d0b816c2c8580ac1001f83d06c0d4198320620c01702d03806c0d0190260480880f),(recBits% 11 0x1b4968ad0da0a314568a50ea1942a84d06a0aaad552a8530a5d4aa8e51aa3145289510a1d4328532864cc91912b055ca714d298524a414728c3d0798f21e032c650c91902a0538a614a1ec3d0790d019c328640bc1742e05a0b215c2b05507e0f41e0350640c01782e05a0740e01a03204c09011),(recBits% 11 0x3692d0da0a3145a8a50ea1942e85507a0d415562aa552a614ba9651ca354628b512a2143a86326648c89902b0558aa14e29a530a594a292520a394628a3c4780cc196324640a91502943d87a0f21e0338660c81742d85a0b015c2b04007e0f81e0350680cc190310600bc1702d03a0700c8130240440800f)]
theorem table34_0 : correct roots z34.1 d34_0 k34_0 = true := by decide +kernel
theorem single34_0 : fast roots z34.1 z34.2 d34_0 k34_0 1 = true := by decide +kernel
def q34_0 := quick z34.1 z34.2 d34_0 k34_0 2
theorem step34_0_0 : (pairRows.take 40).all q34_0 = true := by decide +kernel
theorem step34_0_1 : ((pairRows.drop 40).take 40).all q34_0 = true := by decide +kernel
theorem step34_0_2 : (((pairRows.drop 40).drop 40).take 40).all q34_0 = true := by decide +kernel
theorem step34_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q34_0 = true := by decide +kernel
theorem double34_0 : fast roots z34.1 z34.2 d34_0 k34_0 2 = true := by
  change pairRows.all q34_0 = true
  apply joinRows 40 step34_0_0
  apply joinRows 40 step34_0_1
  apply joinRows 40 step34_0_2
  exact step34_0_3
theorem checked34_0 : check roots z34.1 z34.2 d34_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table34_0 single34_0 double34_0
theorem pass34 : certify roots z34.1 z34.2 d34_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked34_0,Bool.and_self]
  · decide +kernel
theorem ready34 : ready (base roots) (OddTwo.Small.colour z34.1) z34.2 := word lab tri pass34
def z35 : ℕ × Shade := ((recBits% 11 0xd2390504a0840981101a02b804428810921142082904207284504a011221442483104184304510a0132218428840c414c240450640c4150290500540a00e), 4)
def d35_0 : Data := ⟨![[(6, 0), (3, 1), (7, 6), (4, 5), (8, 2)], [(5, 3), (1, 0), (7, 2), (2, 1), (8, 7)], [(0, 1), (5, 0), (6, 2), (1, 8), (4, 3)], [(3, 2), (2, 0), (5, 8), (8, 1), (6, 3)]], ![[], [[132], [258], [132, 258]], [[17], [18]], []]⟩
def k35_0 : Cache := ![(recBits% 11 0xda3b45686d0516a2b45286d0ca1742a84506a0aab155aa8530a5d4aa9451ca2d45289510a1942994324644ac1572ac554a714d296524a39461e83c4780cc194320548a814e2985287c0f41e0340660ca1902f05c0b415c2b0550800fc1e03606a0d0190310600bc0e81c0360680c8130240440800f),(recBits% 11 0x6d1da2b4345a8ad14a1b43284507a0d415562ab552a554a28e51aa2944a8850ca14c9992322640ac1562aa550a714d298528a494828e518a28f41e63c8788cc196328648a814e2983e07b0f41e43c0680cc1943205e0b81682c8580ac1542003e07a0f01a8340640c41802f05a0740d81a0260480880f),(recBits% 11 0x1b4968ed15a0a3145e8b515a2943285d0aa1342283d06556aa954aa8530a5d4b295528a394628b514a2543a86326644c81582ae554aa14e296528a494828c3cc790f019832c650c81522a05387b0f41e43c0660ca1902e05b0b01582003f07c0f41e0360680cc190310600bc0e01b03404c08810),(recBits% 11 0x1b49686d0518a2d4528650ba1542683d06a0aaad552a9530a5d4b29451ca354628b514a254428650a64cc919132055cab15429a530a594a29051ca31451e83cc788f019832c648a91502985287c0f61e83c8680ce1902f05c0b61682c8580ae1582003f07c0d81a8340660c41802f03806c0c8130240440800f)]
theorem table35_0 : correct roots z35.1 d35_0 k35_0 = true := by decide +kernel
theorem single35_0 : fast roots z35.1 z35.2 d35_0 k35_0 1 = true := by decide +kernel
def q35_0 := quick z35.1 z35.2 d35_0 k35_0 2
theorem step35_0_0 : (pairRows.take 40).all q35_0 = true := by decide +kernel
theorem step35_0_1 : ((pairRows.drop 40).take 40).all q35_0 = true := by decide +kernel
theorem step35_0_2 : (((pairRows.drop 40).drop 40).take 40).all q35_0 = true := by decide +kernel
theorem step35_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q35_0 = true := by decide +kernel
theorem double35_0 : fast roots z35.1 z35.2 d35_0 k35_0 2 = true := by
  change pairRows.all q35_0 = true
  apply joinRows 40 step35_0_0
  apply joinRows 40 step35_0_1
  apply joinRows 40 step35_0_2
  exact step35_0_3
theorem checked35_0 : check roots z35.1 z35.2 d35_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table35_0 single35_0 double35_0
theorem pass35 : certify roots z35.1 z35.2 d35_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked35_0,Bool.and_self]
  · decide +kernel
theorem ready35 : ready (base roots) (OddTwo.Small.colour z35.1) z35.2 := word lab tri pass35
def batch : Palette := [z32, z33, z34, z35]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready32
  · exact ready33
  · exact ready34
  · exact ready35
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B32

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B36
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

def z36 : ℕ × Shade := ((recBits% 11 0x1c839029041282302a044057068450520940c81088910212418828c21802885089a10c214420610a41442804b08c0cc150290500941200c), 0)
def d36_0 : Data := ⟨![[(7, 4), (5, 2), (8, 8), (6, 5), (4, 1)], [(3, 4), (7, 7), (2, 5), (5, 1), (1, 3)], [(6, 4), (5, 3), (2, 1), (8, 7), (3, 5)], [(8, 4), (7, 1), (6, 7), (4, 6), (0, 8)]], ![[[48]], [[10], [10, 48]], [[68], [10, 68], [68, 258]], [[17], [65]]]⟩
def k36_0 : Cache := ![(recBits% 11 0x3692d1da0a3145e8ad14a1d42e85509a11415562ab554aa54c29752ca3946a8c516a2543a86324644c81582ac554aa14e298528a494728c514790f019832c650c81522a0538a50f61e83c0670cc1943205d0b61682c0570ac1001f83d0780d81a8340660c81883005e0b81681d03806c0d0190240440800f),(recBits% 11 0x1b4968ad0da0a3145e8ad14a1b42e85509a1141e83505558aad5529852ea5146a8c514a254428532864cc919132055caa95429a530a594a292520a394628a3d0788f0198328648a914e2943e07b0f41e4340670c81742e05b0b41642c0570ac1001f83d06a0d01802f05c0740e01a0320440800f),(recBits% 11 0x6d25a2b414628ad14a1942e85509a0f41a82aab554aa55429852ea554a28e51aa3145a8a510a1d4328532864cc91912b055ca714d29852ca494828e518798f21e032c650c815229c5287b0f41e43c0680ca1902f05d0b816c2d0590b015c2b03f07a0f01a0330640c01782d03a0700d0190260480800f),(recBits% 11 0x3692d1da2b434628b515a1d4368650ba1141e832ac556aa95429852ea594a28e518a294428750a650c89902b055caa95429c534a594a28c5147a0f21e23c0660ca192320540a614a1f03d0790f01a0328640b816c2d0570ac0fc1f03d0780d81a8330640c01782e05a0700d81a0320480880f)]
theorem table36_0 : correct roots z36.1 d36_0 k36_0 = true := by decide +kernel
theorem single36_0 : fast roots z36.1 z36.2 d36_0 k36_0 1 = true := by decide +kernel
def q36_0 := quick z36.1 z36.2 d36_0 k36_0 2
theorem step36_0_0 : (pairRows.take 40).all q36_0 = true := by decide +kernel
theorem step36_0_1 : ((pairRows.drop 40).take 40).all q36_0 = true := by decide +kernel
theorem step36_0_2 : (((pairRows.drop 40).drop 40).take 40).all q36_0 = true := by decide +kernel
theorem step36_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q36_0 = true := by decide +kernel
theorem double36_0 : fast roots z36.1 z36.2 d36_0 k36_0 2 = true := by
  change pairRows.all q36_0 = true
  apply joinRows 40 step36_0_0
  apply joinRows 40 step36_0_1
  apply joinRows 40 step36_0_2
  exact step36_0_3
theorem checked36_0 : check roots z36.1 z36.2 d36_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table36_0 single36_0 double36_0
theorem pass36 : certify roots z36.1 z36.2 d36_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked36_0,Bool.and_self]
  · decide +kernel
theorem ready36 : ready (base roots) (OddTwo.Small.colour z36.1) z36.2 := word lab tri pass36
def z37 : ℕ × Shade := ((recBits% 11 0x390e9148290104604c087028810920640a504a010a21241c610c11422804d0991302102804a08c110190310540a0130250480540a00d), 0)
def d37_0 : Data := ⟨![[(3, 2), (6, 5), (4, 7), (2, 8), (7, 3)], [(1, 8), (7, 5), (8, 7), (0, 4), (6, 1)], [(3, 8), (5, 4), (8, 1), (2, 5), (6, 7)], [(4, 2), (5, 8), (8, 6), (1, 1), (7, 7)]], ![[[80], [12, 80], [80, 260]], [[65], [65, 288]], [[288], [9, 288], [65, 288]], [[48], [48, 136]]]⟩
def k37_0 : Cache := ![(recBits% 11 0x3692d1da2b414628b515a1b43285d0aa1342283d06a0aaad552a952ca554a28d518a2d4528850ea1942993320560ab15429c534a614a29251ca28f41e63c4780cb194324548a814e2985287c0f61e4340650c81782e85b0b41642c0550800f81e83606a0d01883005c06c0d01902604808810),(recBits% 11 0x1b4968ed0518a2f4568a50ea1b42e84d06a0aaad552a8530a594a28e51aa3144a8750a64cc919132055cab1552a8534a614b28e5187a0f31e43c4780cc196328648c814e2985287c0f61e83c8780ce198328640bc1702d8590ae1542003f07c0f41e03606a0d01882e05a0740d81a03204c08810),(recBits% 11 0x6d25a0a314568a50ea1b42e85509a1141a82aac556aa54c296528a3946a8c516a2944a8850ea1942993324644c81562aa550a694c296528a414728c3d0798f21e0330658ca1522a05287c0f61e83c8680ca1902f05d0b81682c8570ac1542003e07a0d81a0330600bc1701d0360680c8130240440800f),(recBits% 11 0xda4b476828c517a2b43a85d0aa1342283505554aa55429752ca554a28c516a294428650a650c9992322560ab9562aa550a714b294524a414728a3d0798cc196328640a914e2943e07b0f41e4340660ca1782e05b0b21602b8560800fc1e83c06c0d0198320600bc1702d03a0700d81a03204c08810)]
theorem table37_0 : correct roots z37.1 d37_0 k37_0 = true := by decide +kernel
theorem single37_0 : fast roots z37.1 z37.2 d37_0 k37_0 1 = true := by decide +kernel
def q37_0 := quick z37.1 z37.2 d37_0 k37_0 2
theorem step37_0_0 : (pairRows.take 40).all q37_0 = true := by decide +kernel
theorem step37_0_1 : ((pairRows.drop 40).take 40).all q37_0 = true := by decide +kernel
theorem step37_0_2 : (((pairRows.drop 40).drop 40).take 40).all q37_0 = true := by decide +kernel
theorem step37_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q37_0 = true := by decide +kernel
theorem double37_0 : fast roots z37.1 z37.2 d37_0 k37_0 2 = true := by
  change pairRows.all q37_0 = true
  apply joinRows 40 step37_0_0
  apply joinRows 40 step37_0_1
  apply joinRows 40 step37_0_2
  exact step37_0_3
theorem checked37_0 : check roots z37.1 z37.2 d37_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table37_0 single37_0 double37_0
theorem pass37 : certify roots z37.1 z37.2 d37_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked37_0,Bool.and_self]
  · decide +kernel
theorem ready37 : ready (base roots) (OddTwo.Small.colour z37.1) z37.2 := word lab tri pass37
def z38 : ℕ × Shade := ((recBits% 11 0xe40a4548640c8082502e03405808e0d10a204248410520941081888910214410608a210c210310610c01482884a090114220330520540700d), 3)
def d38_0 : Data := ⟨![[(1, 1), (0, 8), (7, 0), (6, 2), (5, 6)], [(5, 1), (4, 8), (7, 2), (8, 5), (6, 7)], [(2, 7), (6, 5), (4, 4), (3, 1), (8, 2)], [(8, 0), (7, 6), (5, 7), (3, 5), (2, 1)]], ![[[3], [65], [3, 80]], [[48], [48, 257]], [[24], [260], [65, 260]], [[132], [132, 257]]]⟩
def k38_0 : Cache := ![(recBits% 11 0x1b4768ad0da0a3145e8b515a2943a86d0ca1342283d05558aad54aa8530a5d4aa9451ca3545a89510a14ca191320560ab1552a8538a614b29251c790f11e032c650c91902a0538a50f81ec3d0790f019c330650c81782e85c0b61642c0570aa1001f83e0780d81a0330620c01681d03606409011),(recBits% 11 0x6d25a2b434628b515a2943a8650aa0f41a82aac556aa55429852aa5146a8b514a254428650a64cc91902ae558aa95429a530a594a29051ca30f41e6330658ca1922a4538a60f61e83c0680ce1983205e0b81682c8580ae1542003f07c0f01b0350660c81883005e0b81681d0380680c8130240440800f),(recBits% 11 0x1b4768ad0da0a2f45686d0ca1742a84507a0cab1552a9550a614ba9651ca354628b512a214328532864cc81582ae558a714d294524a39451e63c4780cc192320548a814e2943e0790d019c3285e0ba1682c8580ac1542003e07a0d0198320620bc1702d03806c0d0130240440800f),(recBits% 11 0xda4b476868bd16a2b43a86d0ca1742684506558aa954296528a3946a8a512a2143a8532864cc91912ae558aa95429c534a614b294520a394628a3d0798f11e0330648c81522985287c0f21e0338660c81782e05b0b41642c0570ac1541f03d0780d81a0330640c41782e03806c0d0190260480880f)]
theorem table38_0 : correct roots z38.1 d38_0 k38_0 = true := by decide +kernel
theorem single38_0 : fast roots z38.1 z38.2 d38_0 k38_0 1 = true := by decide +kernel
def q38_0 := quick z38.1 z38.2 d38_0 k38_0 2
theorem step38_0_0 : (pairRows.take 40).all q38_0 = true := by decide +kernel
theorem step38_0_1 : ((pairRows.drop 40).take 40).all q38_0 = true := by decide +kernel
theorem step38_0_2 : (((pairRows.drop 40).drop 40).take 40).all q38_0 = true := by decide +kernel
theorem step38_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q38_0 = true := by decide +kernel
theorem double38_0 : fast roots z38.1 z38.2 d38_0 k38_0 2 = true := by
  change pairRows.all q38_0 = true
  apply joinRows 40 step38_0_0
  apply joinRows 40 step38_0_1
  apply joinRows 40 step38_0_2
  exact step38_0_3
theorem checked38_0 : check roots z38.1 z38.2 d38_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table38_0 single38_0 double38_0
theorem pass38 : certify roots z38.1 z38.2 d38_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked38_0,Bool.and_self]
  · decide +kernel
theorem ready38 : ready (base roots) (OddTwo.Small.colour z38.1) z38.2 := word lab tri pass38
def z39 : ℕ × Shade := ((recBits% 11 0xe42c8348a41c1282304204c06808e09c0b8044288108a0a40e50c88109210418828c2180284428840c01442804a092120228320600ac0b00c), 2)
def d39_0 : Data := ⟨![[(3, 6), (6, 5), (2, 8), (8, 0), (7, 1)], [(4, 0), (2, 6), (5, 4), (3, 7), (8, 3)], [(8, 1), (1, 5), (5, 6), (4, 4), (7, 0)], [(6, 0), (5, 1), (0, 7), (1, 6), (7, 5)]], ![[[12], [68], [9, 68]], [[20], [260], [48, 260]], [[48], [130], [130, 288]], [[3], [65], [48, 65]]]⟩
def k39_0 : Cache := ![(recBits% 11 0x1b49686d0518a2b4528750ca1742a84d07a0aaad552a952ea554a28d518a2d4528850ca14ca19332055caa14e29a530a514929051c7a0f31e43c0660cb194324548a814e2985287b0f41e4340670ca1902f05d0b816c2d0590b015c2b0550800fc1b0350660c41782e03a0700d0190240440800f),(recBits% 11 0x1b47686d0516a294368650ba1542283d06a0aaa954aa8530a5d4b29451ca3545a8a512a2143a8650a650c9992322560ab9562a8534a614b294524a414728a3d0798f1198324640a814c2943e07a0f219c3305e0b816c2c8580ae1582003e0780d81a0330640c41782e03a0700c8130240440800f),(recBits% 11 0x6d25a3b434628bd16a2b43a86d0ca1342283aab554aa55429752ca554a28c514a2143a8650a650c9191320560ab9562aa538a694c294524a414628a3d0780cc196324640a91502985287c0f41e4340660ca1902f05c0b41642b8560aa1001f83e0780d81a8340640c01782e05a0740d81a03204c09011),(recBits% 11 0x1b4968ed15a0a3145e8ad14a1d43285d0aa1141a82aab554aa55429752ca554a28c516a294428650a650c9992322560ab95629c530a594928c3cc790f019832c650c81522a05287c0f61e83c0680ce198328640bc16c2d0590b01582a83f07c0f41e0360680cc190310600b80e81c0340640980f)]
theorem table39_0 : correct roots z39.1 d39_0 k39_0 = true := by decide +kernel
theorem single39_0 : fast roots z39.1 z39.2 d39_0 k39_0 1 = true := by decide +kernel
def q39_0 := quick z39.1 z39.2 d39_0 k39_0 2
theorem step39_0_0 : (pairRows.take 40).all q39_0 = true := by decide +kernel
theorem step39_0_1 : ((pairRows.drop 40).take 40).all q39_0 = true := by decide +kernel
theorem step39_0_2 : (((pairRows.drop 40).drop 40).take 40).all q39_0 = true := by decide +kernel
theorem step39_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q39_0 = true := by decide +kernel
theorem double39_0 : fast roots z39.1 z39.2 d39_0 k39_0 2 = true := by
  change pairRows.all q39_0 = true
  apply joinRows 40 step39_0_0
  apply joinRows 40 step39_0_1
  apply joinRows 40 step39_0_2
  exact step39_0_3
theorem checked39_0 : check roots z39.1 z39.2 d39_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table39_0 single39_0 double39_0
theorem pass39 : certify roots z39.1 z39.2 d39_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked39_0,Bool.and_self]
  · decide +kernel
theorem ready39 : ready (base roots) (OddTwo.Small.colour z39.1) z39.2 := word lab tri pass39
def batch : Palette := [z36, z37, z38, z39]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready36
  · exact ready37
  · exact ready38
  · exact ready39
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B36

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B40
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

def z40 : ℕ × Shade := ((recBits% 11 0xe42c8390291c808230191122142082d0294222444488109208304510a0134264428840c014828049090118228310600a81302504805c0700c), 1)
def d40_0 : Data := ⟨![[(6, 5), (7, 3), (4, 8), (0, 0), (1, 7)], [(2, 0), (7, 5), (6, 6), (8, 3), (5, 4)], [(7, 4), (5, 7), (3, 0), (8, 5), (6, 3)], [(4, 0), (8, 6), (2, 4), (3, 2), (5, 8)]], ![[[3], [18], [130]], [], [[40], [40, 80]], [[48], [260], [48, 257]]]⟩
def k40_0 : Cache := ![(recBits% 11 0xda4b4768ad0da0a3145e8b515a2943285d0aa1341e83505558aad552a8530a5d4b29451aa2944a8750a650c99912ae558aa94d29852ca494728c3d0798f11e0330658ca1922a4538a50f81ec3c8780d019c3285d0b41642b0550800fc1f03c06a0d01983205e0b81681d03406408810),(recBits% 11 0x6d15a1b414628b515a1d43285d07a0d415562ab550a614ba9651ca354628a512a2143a85326644c81582ae554a714d296528a494828c514798f21e23c0658ca19029c530a50f81ec3d0790f01a0338660bc1702d85a0b21602b0550800f81e8350680cc190310600bc1702d03a0700d81a0260480880f),(recBits% 11 0x6d25a2b414628b515a2943a85d0aa1341e832ac556aa54c29752ca554728d518a2d44a8850ea18c999232255cab15429a530a594a29051ca31451e83cc790f0198320540a714a1f03d8790f01a0330650c81742e05b0b41642c0570ac1541f83d0780d81a8330620c01681d03806c0d0190260440800f),(recBits% 11 0x6d1da2b414628a50ea1b43284d08a0aab1552a8530a5d4aa9451aa3145a8a512a1d4328532864cc89582ae554aa14e29852ca514929051ca31451e43c4650c91902a0538a614a1f03d0790d019c3285e0ba1702d8590b015c2003d0780d8198320620bc1702d0380680c8130240440800f)]
theorem table40_0 : correct roots z40.1 d40_0 k40_0 = true := by decide +kernel
theorem single40_0 : fast roots z40.1 z40.2 d40_0 k40_0 1 = true := by decide +kernel
def q40_0 := quick z40.1 z40.2 d40_0 k40_0 2
theorem step40_0_0 : (pairRows.take 40).all q40_0 = true := by decide +kernel
theorem step40_0_1 : ((pairRows.drop 40).take 40).all q40_0 = true := by decide +kernel
theorem step40_0_2 : (((pairRows.drop 40).drop 40).take 40).all q40_0 = true := by decide +kernel
theorem step40_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q40_0 = true := by decide +kernel
theorem double40_0 : fast roots z40.1 z40.2 d40_0 k40_0 2 = true := by
  change pairRows.all q40_0 = true
  apply joinRows 40 step40_0_0
  apply joinRows 40 step40_0_1
  apply joinRows 40 step40_0_2
  exact step40_0_3
theorem checked40_0 : check roots z40.1 z40.2 d40_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table40_0 single40_0 double40_0
theorem pass40 : certify roots z40.1 z40.2 d40_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked40_0,Bool.and_self]
  · decide +kernel
theorem ready40 : ready (base roots) (OddTwo.Small.colour z40.1) z40.2 := word lab tri pass40
def z41 : ℕ × Shade := ((recBits% 11 0x3906414808270260440670688908a104148250420640a508a0940224424831041842885089810a210308600a4140250490640c41802a0500900a80f), 3)
def d41_0 : Data := ⟨![[(8, 6), (1, 4), (4, 1), (5, 0), (3, 2)], [(3, 8), (5, 7), (7, 1), (2, 0), (6, 6)], [(8, 1), (1, 0), (7, 5), (0, 7), (2, 6)], [(6, 1), (5, 2), (4, 8), (8, 7), (7, 0)]], ![[[18], [40], [48]], [[12], [40], [12, 129]], [[129], [130], [130, 260]], [[80]]]⟩
def k41_0 : Cache := ![(recBits% 11 0x3692d15a1a3145e8b515a1d43686509a1141d55aaa550a614ba9652aa514728d518a2944a8850ea18ca193322640ac1572ac550a694c294524a414728c5147a0f0194324548a714c2943d8790f01a0338650c81782e8590ac1541f83e07a0f01a8340640c01702d03806c0d0190260480880f),(recBits% 11 0x6d25a3b456828c516a2b43a86d0ca1742a84d08a0f41a82aac556aa54c295528a3946a8a510a1942993324640ab1552a8534a614b294520a394628a3d0798f21e032c650a915029c5287c0f61e83c8680cc1943205d0b816c2d0590ae1582a84007c0d81a8340660c41802e03a06c0d01902604808810),(recBits% 11 0x1b4968ed0d17a2d4568750da1942683d06558aad54aa852ea554a28e514a1942994324644c81572ac554aa14e29a530a514928c5147a0f31e43c4780cb194324640a914e2985287c0f61e83c8780ce1943205d0b81682c8570aa0f81e83c06c0d41903105e0b80d81a03204c0880f),(recBits% 11 0xda4b456828c515a2943a8650ba1542683d06a0aaad552a9550a5d4b295528a3145a8a510a1d43285328644ac1572ac554a714d298524a414728c3d0798f019832c650c81522a0538a50f81ec3c8780d019c328640bc1742d85a0b01582a84007c0f41e03606a0d0198320620c01782e03a0700d8190260480800f)]
theorem table41_0 : correct roots z41.1 d41_0 k41_0 = true := by decide +kernel
theorem single41_0 : fast roots z41.1 z41.2 d41_0 k41_0 1 = true := by decide +kernel
def q41_0 := quick z41.1 z41.2 d41_0 k41_0 2
theorem step41_0_0 : (pairRows.take 40).all q41_0 = true := by decide +kernel
theorem step41_0_1 : ((pairRows.drop 40).take 40).all q41_0 = true := by decide +kernel
theorem step41_0_2 : (((pairRows.drop 40).drop 40).take 40).all q41_0 = true := by decide +kernel
theorem step41_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q41_0 = true := by decide +kernel
theorem double41_0 : fast roots z41.1 z41.2 d41_0 k41_0 2 = true := by
  change pairRows.all q41_0 = true
  apply joinRows 40 step41_0_0
  apply joinRows 40 step41_0_1
  apply joinRows 40 step41_0_2
  exact step41_0_3
theorem checked41_0 : check roots z41.1 z41.2 d41_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table41_0 single41_0 double41_0
theorem pass41 : certify roots z41.1 z41.2 d41_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked41_0,Bool.and_self]
  · decide +kernel
theorem ready41 : ready (base roots) (OddTwo.Small.colour z41.1) z41.2 := word lab tri pass41
def z42 : ℕ × Shade := ((recBits% 11 0xe43a454869048182502203405704e0510a124208250420640a810a1140222440848c1180288430840c01482884a08a0cc1502804a0900a00f), 2)
def d42_0 : Data := ⟨![[(6, 8), (1, 7), (8, 0), (5, 1), (3, 6)], [(7, 1), (6, 4), (5, 7), (4, 0), (8, 3)], [(8, 5), (7, 0), (4, 7), (5, 8), (0, 4)], [(7, 4), (3, 0), (6, 1), (2, 7), (1, 6)]], ![[[258], [12, 258]], [[48]], [[33], [129]], []]⟩
def k42_0 : Cache := ![(recBits% 11 0x3692d0da0a3145e8ad14a1d42a84506a0aaad552a9550a614ba9652aa514728d518a2944a8850ea14ca193324644ac1572ac554a714d298524a41461e83c8788f0194324640a914e2985287a0f21e0338660ca1902f05d0b81682c8580ae1582a83f07c0f41a8340640c01782e05a0740d81a03204c09011),(recBits% 11 0x6d1da1b4145e8b514a1b43285d08a0f41a82aac556aa954a9852ea594aa8d518a2d44a8850c650c91902ae558aa14e29a530a514928e514788f019832c640a91502985287c0f41e4340660ca1902f05c0b41642b8560aa1001f83e07a0f01b0350680cc1903005e0b81681d03806c0d0130240440800f),(recBits% 11 0x3692d15a1a2f45a8ad0ea1b43285d08a0f419562ab554aa14c29752ca3946a8c514a2142994326644ac1572ac554aa14e29a530a594a29051ca28f41e23c0650c919029c5307c0f61e43c0680ce1943205d0b61682c0560aa1001f03d0780d81a8340660c01782e05a0700d81a0320440800f),(recBits% 11 0x1b4968ed15a1b414628b515a1b42e85508a0f41a82aac556aa94c29652aa354628b512a1d43194326644c81582aa550a694b294524a41451e83cc790f11e0330658ca1522a0538a614a1f03d8780cc1943205d0b816c2c8580ae1582a84007c0f01a8340640c41802f05a0740d0190240440800f)]
theorem table42_0 : correct roots z42.1 d42_0 k42_0 = true := by decide +kernel
theorem single42_0 : fast roots z42.1 z42.2 d42_0 k42_0 1 = true := by decide +kernel
def q42_0 := quick z42.1 z42.2 d42_0 k42_0 2
theorem step42_0_0 : (pairRows.take 40).all q42_0 = true := by decide +kernel
theorem step42_0_1 : ((pairRows.drop 40).take 40).all q42_0 = true := by decide +kernel
theorem step42_0_2 : (((pairRows.drop 40).drop 40).take 40).all q42_0 = true := by decide +kernel
theorem step42_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q42_0 = true := by decide +kernel
theorem double42_0 : fast roots z42.1 z42.2 d42_0 k42_0 2 = true := by
  change pairRows.all q42_0 = true
  apply joinRows 40 step42_0_0
  apply joinRows 40 step42_0_1
  apply joinRows 40 step42_0_2
  exact step42_0_3
theorem checked42_0 : check roots z42.1 z42.2 d42_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table42_0 single42_0 double42_0
theorem pass42 : certify roots z42.1 z42.2 d42_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked42_0,Bool.and_self]
  · decide +kernel
theorem ready42 : ready (base roots) (OddTwo.Small.colour z42.1) z42.2 := word lab tri pass42
def z43 : ℕ × Shade := ((recBits% 11 0xe4390104a08c0980d011c0b8044488108a042824408510820e308608c0142268430850c01482804a0920c8188300520a0130150280380680c), 1)
def d43_0 : Data := ⟨![[(4, 4), (6, 6), (3, 8), (5, 0), (8, 7)], [(6, 4), (5, 8), (7, 6), (2, 0), (8, 3)], [(1, 8), (7, 7), (0, 2), (8, 4), (4, 3)], [(3, 6), (6, 7), (7, 4), (5, 5), (2, 8)]], ![[[48], [48, 65]], [[260], [65, 260]], [[3], [258], [48, 258]], [[12], [136], [65, 136]]]⟩
def k43_0 : Cache := ![(recBits% 11 0x6d15a1b4145e8b514a1b43285d0aa1141e83505558aad54aa8530a5d4b295528a394628b514a254428750ca14ca193324560ab9562a8538a694c294524a41451e43c4660c91902a4538a50f81ec3c8680ce1983285e0ba1702c8570ac0fc1e83c06c0d4198320620c01701d03806c0d0190240440800f),(recBits% 11 0xda3b456828ad14a1b43285d0aa1141e83505558aad54aa8530a554a28e516a2944a8850ca14ca193324644ac1562aa538a694c296524a41471e83cc790f019832c650c81522a05287c0f61e83c8780d0198328640bc1742d85a0b215c2b0550800f81e83c06a0d0198320620c01782e0360680c8130240440800f),(recBits% 11 0xda4b45686d0518a2d4568a50ea1742683505558aad552a8530a5d4a28e51aa3144a8850a64cc89902b055cab1552a8538a694c296524a41461e63c8780cc196324640a91502985287b0f41e43c0670cc1943205d0b816c2c0560aa1001f83e0780d41a0330620b81681c03406409812),(recBits% 11 0x1b4968ad0da0a2f45a8ad0ea1b43285d0aa1341e83505558aa54ba95528a3946a8b514a254428650a650c999232055cab15429c530a514828e5147a0f21e0330650c915229c5307c0f61e83c8660ca1902f05d0b816c2c8580ae1582a83f07c0d81a8340660c41802e03806c0d0190260480880f)]
theorem table43_0 : correct roots z43.1 d43_0 k43_0 = true := by decide +kernel
theorem single43_0 : fast roots z43.1 z43.2 d43_0 k43_0 1 = true := by decide +kernel
def q43_0 := quick z43.1 z43.2 d43_0 k43_0 2
theorem step43_0_0 : (pairRows.take 40).all q43_0 = true := by decide +kernel
theorem step43_0_1 : ((pairRows.drop 40).take 40).all q43_0 = true := by decide +kernel
theorem step43_0_2 : (((pairRows.drop 40).drop 40).take 40).all q43_0 = true := by decide +kernel
theorem step43_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q43_0 = true := by decide +kernel
theorem double43_0 : fast roots z43.1 z43.2 d43_0 k43_0 2 = true := by
  change pairRows.all q43_0 = true
  apply joinRows 40 step43_0_0
  apply joinRows 40 step43_0_1
  apply joinRows 40 step43_0_2
  exact step43_0_3
theorem checked43_0 : check roots z43.1 z43.2 d43_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table43_0 single43_0 double43_0
theorem pass43 : certify roots z43.1 z43.2 d43_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked43_0,Bool.and_self]
  · decide +kernel
theorem ready43 : ready (base roots) (OddTwo.Small.colour z43.1) z43.2 := word lab tri pass43
def batch : Palette := [z40, z41, z42, z43]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready40
  · exact ready41
  · exact ready42
  · exact ready43
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B40

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B44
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

def z44 : ℕ × Shade := ((recBits% 11 0xe41a4548640412815021c1a224428810820a41281902112220420831052083084d099130214420620c014c248480880c41802904c0580a80f), 1)
def d44_0 : Data := ⟨![[(8, 3), (4, 6), (5, 5), (2, 2), (7, 0)], [(6, 2), (8, 7), (1, 4), (2, 0), (5, 6)], [(6, 3), (0, 2), (7, 4), (8, 8), (4, 7)], [(3, 8), (6, 4), (5, 2), (1, 0), (7, 3)]], ![[], [[260]], [[65], [65, 260]], [[10], [40]]]⟩
def k44_0 : Cache := ![(recBits% 11 0x3692d1da1a3145a8ad0ea1b42e84507a0caad552a9550a594aa9451aa314528850ca14c9992320560aa95429c534a614b294524a414728c5147a0f31e032c648c81522a05307c0f61e0340660c81782e85c0b21602b8550800f81e8360680cc190310600bc1702d03a06c0c8130240440800f),(recBits% 11 0xda3b456828c514a1d43685509a0f415562ab554aa14c29652aa5146a8b514a254428750ca14ca192322560ab15529c534a594929051c798f11e0328648c815029c530a50f81ec3d0790f01a0330650c81782e85b0b41642c0570ac1542003e07a0f01b0350660c41802e05a06c0d0190260480800f),(recBits% 11 0x3692d15a1b414628ad14a1d43285d0aa1341e82aab552aa14c29752aa514728d516a2944a8850a64cc91912b055cab15529c534a614b29051c798f11e0330658ca192320548a814e1ec3d0790f0198328640ba1702d8580ae1542003f07c0f41b0350680c81883005a0740e01b03204c0880f),(recBits% 11 0x1b4968ed0da0a3145e8b514a1d43285d0aa1341e83505556aa954a9752ca554a28c516a294428750ca14ca192320560ab9562a8538a614a292520a39451e83cc780cc1922a0530a50f81ec3d0790d019c330650b816c2d0590b015c2b05507e0f81e8360660c41802f03a0700d81a03204c08810)]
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
def z45 : ℕ × Shade := ((recBits% 11 0x390e91521901046054098110191021241482103205408504a0112220424838c2182300510a0132260428610a4144250460880c81883005609412014), 2)
def d45_0 : Data := ⟨![[(6, 4), (2, 0), (8, 3), (1, 1), (7, 6)], [(6, 7), (5, 4), (1, 6), (8, 5), (3, 0)], [(4, 0), (2, 8), (5, 6), (3, 4), (6, 1)], [(8, 0), (4, 1), (5, 8), (7, 3), (0, 6)]], ![[[132], [132, 258], [132, 288]], [[40], [258], [40, 258]], [[20], [20, 136]], [[288], [9, 288], [129, 288]]]⟩
def k45_0 : Cache := ![(recBits% 11 0x6d25a1b414628bd14a1d42e85509a11419552a9550a5d4b28c516a294428750ca14ca193322560ab95629c530a594929051ca30f41e63c8788f019832c650c91902a4540a714c2943e07b0f41e43c0670cc1902f05c0b61642c0570ac1542003f07c0f01b0340660c81883005c0b40e81b03204c0880f),(recBits% 11 0x3692d15a0a3145a8ad14a1d42e84d07a0aaad552a9550a614ba96528a3945a8a512a2143a8632864cc91912b0558aa94e29a52ca494828e5187a0f31e4328640a915029c5287b0f41e43c0680ce1943205e0ba1682c8570ac1541f83e07a0d4198320600bc1702d03a0700d81a0320480800f),(recBits% 11 0x1b47686d0518a2f45a8a50ea1b43285d0aa1341e83505554aa55429852ca514728d518a2d45289510a1d43285326648c89572ac550a694c296528a414728a3d0798f1198324640a91502985287c0f41e4340670bc1702d8590b015c2b04007c0f01b0340640c41782e05a0700d81902604808810),(recBits% 11 0xda4b474628bd16a2b43a86d0ca1742283d06558aa95429852ca554a28e518a2d4528750ca14ca192320560ab9562aa550a714d29852ca514828c5147a0f31e0330658c91902a0530a50f81ec3d0780ce1983205e0ba1702d0580ae1542003f07c0f41e03606a0cc1902f05c0b40e01b03204808810)]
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
def z46 : ℕ × Shade := ((recBits% 11 0x390e914829032020840a8110160238270088510212410814a011222244084907182280430850c4184300520a2124240460660a8148160280380680c), 1)
def d46_0 : Data := ⟨![[(8, 6), (4, 0), (6, 3), (1, 8), (7, 7)], [(2, 3), (7, 0), (8, 2), (1, 4), (5, 8)], [(4, 5), (6, 0), (7, 6), (3, 2), (5, 4)], [(6, 6), (3, 5), (8, 0), (2, 2), (5, 3)]], ![[[18], [18, 288]], [[132], [48, 132], [132, 288]], [[48]], []]⟩
def k46_0 : Cache := ![(recBits% 11 0x368ed15a1a3145e8b515a1d43285d09a1141955aa9550a5d4b295528a3145a8a510a1d4328532864cc81572aa550a714b294524a31451e83cc790f019832c650c91902a4540a714c1ec3d0780d019c3305e0b41642c0570aa1001f03d0780d81a0330620c01782d03a0700d81a0320440800f),(recBits% 11 0xda3b436828c517a2b43a85d0aa13422832ac556aa94c29651ca3145289510a14ca193324644c81582ae558aa94e296528a414728c514798f11e032c650c91902a0538a614a1f03d87a0f21e0340670cc1942f05c0b61642b8560aa0fc1f03d06c0d0198320620c01782d03a0700d81a0260440800f),(recBits% 11 0xda3b45686d0518a2f45a8ad14a1d4368650ba1342283d06a0aab154aa852ea554a28e51aa2d4528950ca14ca193324560ab9562a8538a614a292520a39451e43c4650c91902a0530a50f81e83c8680ce1942f05d0b816c2c0570ac1001f03d0780d8198320620bc1681d03806c0d0130240440800f),(recBits% 11 0x1b47686d0518a2b4528750da1542283505556aa95429852ca554a28e51aa3145a8a512a1d4328532864cc91912b0558aa94e29852ca494828e518790f11e032c650c815029c5307c0f61e83c0680cc1942e85c0b61682c8580ae1582a84007c0f01b0350680c41802d03a06c0c8130240440800f)]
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
def z47 : ℕ × Shade := ((recBits% 11 0x1c8590640c8082504205405706885092094105088810920c414820c01442684c89810c210310610c0144228440620c01502804805c0700d), 2)
def d47_0 : Data := ⟨![[(8, 7), (7, 5), (2, 6), (1, 8), (6, 3)], [(4, 8), (5, 6), (8, 1), (2, 0), (7, 7)], [(0, 4), (7, 1), (8, 8), (6, 5), (3, 6)], [(1, 1), (4, 5), (6, 6), (5, 0), (3, 8)]], ![[[130], [260], [130, 260]], [[48], [48, 129], [48, 132]], [[9], [9, 260]], [[10], [18], [48]]]⟩
def k47_0 : Cache := ![(recBits% 11 0xda3b456868c517a1d43285d09a1141e832ac556aa95429852ea514628a512a2143a85326648c89902ae554aa14c296528a414728c3d0798f21e23c0660cb194324640a915029c5287c0f61e83c8680ce1943205e0b816c2d0580ae1582a83f07a0f01b0340640c41802f05c0b40e81a03204c0800f),(recBits% 11 0x3692d1da0a314568a50ea1b42e85509a1141a82aab554aa55429652aa5146a8c516a2943a8650a650c9992322560aa95429c534a614b294520a394628a3d0798cc196328640a915029c5287b0f41e4340660ca1782e05b0b21602b8560800f81e83c06c0d41a0330640c41802e05a0740d81a0260480880f),(recBits% 11 0x6d25a3b436828c515a2943a86d0ba13422832ab554aa14c29752ca3946a8c514a2544287328648c89582ac550a714c296528a494728c3d0798f21e032c650c915229c5307b0f41e43c0680ce198328640bc1742e05b0b41642c0570ac0fc1f03d0780d0198320600bc0e81c03404808810),(recBits% 11 0x1b4968ad0da0a3145e8b514a1d4368650ba1342283d06a0aaad552a9550a614ba9652aa514728d518a2d44a8750ca14ca193320560ab95529c534a5949290518a28f41e4328648c815229c5287b0f41e0340670cc1902f05c0b21602b85507e0f81e83c06a0d01802f05c0700d81a03204c09010)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B44
