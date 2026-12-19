module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B16
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [224, 292, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z16 : ℕ × Shade := ((recBits% 11 0x390b20d21a4124205408704e011122144082d021122224288490820a308508870c61482885009211422032050098128190300580a00e), 0)
def d16_0 : Data := ⟨![[(2, 2), (5, 7), (4, 5), (8, 4), (7, 3)], [(6, 1), (5, 3), (8, 7), (2, 8), (7, 2)], [(6, 4), (5, 6), (3, 5), (0, 7), (8, 8)], [(6, 8), (1, 6), (8, 2), (4, 1), (7, 4)]], ![[[20], [48], [6, 48]], [], [[9], [33], [12, 33]], [[18], [130]]]⟩
def k16_0 : Cache := ![(recBits% 11 0xd0ea1742a84d07a0d41555aaa550a5d4b29551aa3145a8a510a1d4328532864cc89902b055cab15529c534a614a292520a39461e83c0660cb1942b8568ac1542a4540a714a1f03d8790f01a03385e0ba16c2c0560aa1001f03d06c0d41a0330640c41802f05c0b41082003e0740e01a0260440800f),(recBits% 11 0x343a86d0ba1542684506a0aaad54aa852ca554a28c516a294428750c650c9992322560ab15529c534a594828e5187a0f31e43c0658ca1902b8568ac1542a4538a50f81e83c8780d01943205d0b816c2d0590b015c2a84007c0f41e03606a0d0198310600bc1702d0440800f01d0360680c8130240440800f),(recBits% 11 0x343685d0aa0f41a82aac552aa14c29752ca554a28d518a2d4528950ea1942994326648c89582ae558a714c296524a39461e83cc790cc196320570ad1582a8538a50f61e43c0680cc1943205e0ba1702d85a0b215c2b0550800fc1e83606a0cc1903105a0881082003e0780e81a03204c08810),(recBits% 11 0x343a86d0aa1342283505556aa954aa852ea594aa9451aa3143a8650a650c91912b055cab14e29a530a494828c3c8788f019832c648c815c2b4560aa1522a0538a60f81e83c8680cc1943205e0b41642b8560aa0fc1f03d0780d81a0320620c01782d0440841001e03a0700d81a0320480880f)]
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
def z17 : ℕ × Shade := ((recBits% 11 0xe42a454824949192102202c04702e01112214408410520940e50089111212418610c1140228440610961182203304c0940c81802a0380680c), 1)
def d17_0 : Data := ⟨![[(8, 0), (4, 3), (7, 2), (5, 4), (6, 7)], [(3, 4), (8, 8), (4, 7), (2, 5), (7, 0)], [(5, 8), (1, 4), (3, 3), (8, 2), (6, 0)], [(5, 2), (6, 8), (7, 5), (2, 4), (8, 6)]], ![[], [[12], [20], [136]], [[10], [66], [12, 66]], [[68], [34, 68]]]⟩
def k17_0 : Cache := ![(recBits% 11 0xd0ea1b43285d09a1141d55aa9550a614ba95528a3946a8b514a254428650a64cc91902ae558aa95429a52ca514728c5147a0f21e0330650c91902b8560ab1542a4538a60f81ec3c0680ce1982f05d0b81682c8580ae1542003f07c0f41e03606a0d0198310600bc1702d0440841001e03a0700d0190240440800f),(recBits% 11 0xd0ea1b43285509a1141e82aab552a594aa9451aa3145a8a510a1d42994326644c81582ac554aa14e29a530a594a292520a39461e83cc788f019832c650c915c2b0558aa15029c530a50f81ec3c8650c81782e85a0b21582a84007c0d41a0330620c01782e0440800f81e03a06c0d0190260480800f),(recBits% 11 0x1a1d43285509a0d415562ab552aa14c29752ca554a28e51aa3145289510a1d43193324644c81572ac554aa14c294520a39451e83cc790f119832c648ae15a2b0540a714c1f03c8780ce198328640bc1742e0590b015c2b0550800fc1e8350640c41802e05a0881081e03a06c0d0190260480880f),(recBits% 11 0x34368650ba1542283d06a0aab155aa9550a614aa9451aa2d45289510a14ca193324640ab15429c534a614928e514798f21e2330658ca1922b8568ab1522a0538a60f81ec3d0790d0198328640bc1742e05a0b21602b0550800f81e03606a0d0198320600bc1702d0440800f81e03a06c0d0130240440800f)]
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
def z18 : ℕ × Shade := ((recBits% 11 0xe41c8124a48c0980ce0910a13414825042042824408490820c414820c2182300508a0114220318520a0120230450640c41802a04c0900a80f), 2)
def d18_0 : Data := ⟨![[(5, 1), (2, 4), (7, 0), (8, 8), (6, 6)], [(8, 5), (4, 4), (0, 3), (7, 6), (6, 8)], [(3, 1), (6, 5), (8, 7), (4, 0), (1, 6)], [(2, 3), (8, 1), (7, 5), (5, 8), (3, 6)]], ![[[68], [132]], [[17], [257], [132, 257]], [[18], [18, 65]], [[40], [132], [40, 129]]]⟩
def k18_0 : Cache := ![(recBits% 11 0xd0ea1942e85509a0f415562ab552aa14c29451ca3545a8a512a2143193324644c81572ac534a614b294520a394628a3d0798f21e2330658ca1922b8568ac1562a4540a60f81e83c8780d019c330640bc1742e05b0b015c2b0550800fc1f03c06c0d41a0320620c01782e05a0881081e03a0700d8190260440800f),(recBits% 11 0xd0ea1b43285d09a10ab1552a9550a594aa9451ca3145a8a512a1942993324640ab9562aa550a694b294520a31451e83cc790f019832c648c815c2b4560ab1522a0530a50f61e83c0680ce1982f05d0b81682c8550800fc1f03d0780d81a8340640c41802e0440841001f03c0740e01a0320480800f),(recBits% 11 0xd0da1742a84d08a0d415562ab554aa54c29752ca554a28d516a2944a8850ea18ca192320560ab95629a530a51492905147a0f11e0330658ca1922b4560aa15229c530a50f81e83c8680cc1902e05b0ae1582a84007e0f41a8340660c41802f04007c0f01d03806c0d0190240440800f),(recBits% 11 0x68750da1942a84d08a0f41555aa9550a614aa8e51aa2d45289510a14ca193324644c81582ae558a714d29852ca494828e518a28f41e43c4780ca1922b8558aa15229c530a50f41e43c0680ce1942f05d0b81682c0570ac1541f83e07a0d41a0330640c01702d0440841001f03a0700d81a0260440800f)]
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
def z19 : ℕ × Shade := ((recBits% 11 0xe42c83482494919210260440670488d08a104148250414122642884905208308600a114021c2904b08c114220320600a4130250300540700c), 3)
def d19_0 : Data := ⟨![[(8, 0), (4, 1), (5, 2), (2, 6), (7, 5)], [(8, 5), (7, 2), (5, 1), (1, 4), (6, 0)], [(3, 4), (6, 7), (8, 8), (7, 1), (2, 0)], [(5, 6), (3, 7), (6, 5), (8, 2), (0, 1)]], ![[[48]], [[34]], [[68], [136]], [[9], [9, 80]]]⟩
def k19_0 : Cache := ![(recBits% 11 0x68750da1942e84d08a0f41955aaa552aa14b295528a354628b514a2143a8632864cc81582ac554aa14e29852ca514929051ca31451e63c0660cb192320570ad1562a4540a614a1f03d87a0d01983205e0ba1702d0590b015c2a83e07a0f01b0350660c81882f05c0b41102003c0740d0190240440800f),(recBits% 11 0x68750ca1742683d06558aad552a8530a5d4b29451ca314528850ea14c999232055cab1552a8530a594a29051ca31451e83cc788cc196324640ab1542a4540a614a1ec3d0790f01a0330650c81782e05b0b41642c0570ac1542003f07c0f41b0340640c41802f05c0b41101f03c0740e01b03204c08810),(recBits% 11 0x68750da1742a84d08a0cab154a9652aa514728c514a1d4328532864cc91902ae550a714d298528a494828e5147a0f31e43c4780cc196328648ad1582ac550a91502985287b0f41e4338660ca1782e85b0b41642c0570aa0fc1f03d06c0d41a0330620c01782e04007c0f01c0360680c8130240440800f),(recBits% 11 0xd0ea1942e85507a0d415562ab554aa14c29752ca554a28e51aa314528850ea1942994322640ac1572aa550a714d296520a31451e83cc788cc196328570ad1582ac540a714c1f03d87a0f01a0338660ca1902f05d0b816c2d0580ae1542003f0780d81a0320600bc1082003e0780d81a0320480800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B16
