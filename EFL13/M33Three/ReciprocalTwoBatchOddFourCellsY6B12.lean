module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6.B12
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [131, 304, 328, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z12 : ℕ × Shade := ((recBits% 11 0x3846915219810260440660090920a2144083906a0c302600a111222042c828a214228049091114218420630a2140248320540a012017), 3)
def d12_0 : Data := ⟨![[(8, 5), (7, 8), (2, 7), (5, 2), (3, 0)], [(6, 7), (4, 5), (5, 8), (1, 1), (8, 0)], [(1, 6), (8, 7), (7, 4), (6, 0), (2, 1)], [(0, 6), (8, 8), (7, 5), (3, 2), (4, 7)]], ![[[40], [160], [68, 160]], [[66], [17, 66]], [[6], [192], [6, 257]], [[24], [144], [24, 33]]]⟩
def k12_0 : Cache := ![(recBits% 11 0x1a1d4368650ba1342283d06788f0de13c0644c816a2d35a4b4155aaa550790f11e13c0650c9992322640ac1572aa538a694c294524a394628a324640b816a2d0570ac1562a8548a714c1ec3d0780d019c328640bc1702d85a0b015c2b05507e0f41e0350680cc1802f05c0b41081f03c0740e019),(recBits% 11 0x68650ba1542283d06a0af11e13c1646c85902d45a6b49682ac556aa954aa83c878cf0994326648ac1572ac538a594929051ca30cc1963245c0b716a2d0570ab1542a4540a50f81ec3c0680ce1983205e0b81682c0570aa1001f83e07a0f01b0340640c41782e05a0800f81e03a0700d019),(recBits% 11 0x1a1d43686509a11415e0bc0648c85902d45a6b45562ab552aa0f21e23c2780ca191320558aa95429c530a594928e518a28cc196328640b716c2d4570ad1562a4540a714c2943e07b0f41e43c0670cc1943205e0ba1702d8590ae1582a83f07a0f01b0350680cc1802f05c0b41001f03806c0d019),(recBits% 11 0xd0ea1b43285509a1141de23c3782f0192323642c8169ad1558aa5541e43c6788f09e0326648c89902b055caa95429c534a614a29251ca30ca1923205c0b716c2d4570ad1582ac550a91502983d0780ce198328640b816c2d0580ae1582003e07a0f01b0330640c41782e0440841001f03c0740e01b)]
theorem table12_0 : correct roots z12.1 d12_0 k12_0 = true := by decide +kernel
theorem single12_0 : fast roots z12.1 z12.2 d12_0 k12_0 1 = true := by decide +kernel
def q12_0 := quick z12.1 z12.2 d12_0 k12_0 2
theorem step12_0_0 : (pairRows.take 40).all q12_0 = true := by decide +kernel
theorem step12_0_1 : ((pairRows.drop 40).take 40).all q12_0 = true := by decide +kernel
theorem step12_0_2 : (((pairRows.drop 40).drop 40).take 40).all q12_0 = true := by decide +kernel
theorem step12_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q12_0 = true := by decide +kernel
theorem double12_0 : fast roots z12.1 z12.2 d12_0 k12_0 2 = true := by
  change pairRows.all q12_0 = true
  apply joinRows 40 step12_0_0
  apply joinRows 40 step12_0_1
  apply joinRows 40 step12_0_2
  exact step12_0_3
theorem checked12_0 : check roots z12.1 z12.2 d12_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table12_0 single12_0 double12_0
theorem pass12 : certify roots z12.1 z12.2 d12_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked12_0,Bool.and_self]
  · decide +kernel
theorem ready12 : ready (base roots) (OddTwo.Small.colour z12.1) z12.2 := word lab tri pass12
def z13 : ℕ × Shade := ((recBits% 11 0x384b08d2198330205c06808c0d4128150090920221440838c11802804288490820a410510901142243185108c114220320620c01402604a0680c017), 5)
def d13_0 : Data := ⟨![[(1, 3), (8, 0), (0, 1), (4, 4), (7, 2)], [(5, 8), (7, 0), (8, 4), (2, 3), (1, 2)], [(0, 2), (6, 6), (2, 4), (8, 1), (3, 0)], [(7, 1), (5, 2), (6, 4), (4, 6), (8, 7)]], ![[[18]], [[258], [68, 258], [136, 258]], [[9], [68], [9, 36]], [[80], [160], [80, 160]]]⟩
def k13_0 : Cache := ![(recBits% 11 0x68750da1942684505786f09e0bc0646c8990b205a4b45682ab554aa4f21e33c4784f0194322640ac1572ac550a714d29852ca494828c330650c91902e05b8b51682b8568ac1562a4540a50f81e83c8780cc1943205e0b81642b0550800fc1f03d0780d81a8330620c01702d0440841001f03a0700d019),(recBits% 11 0xd0da1742684506a0af11e1bc2648c8d912d45a6b49682ac554aa0f21e33c4784ca193324644c81582ac550a694c296528a494728c514660cb1922e05b0b515a2b0558a915029c3e07b0f41e4330650c81742e05a0b21602b8560aa1001f03d0780d41a0330640c41802f05c0b41001f03c0740d81a),(recBits% 11 0x1a1d43285d0aa1341e833c4786f09e0324646c8990b205a8b4d692d15a0aad552a9550790f19e23c0650c91902ae550a714d298528a494828e32c648c81702d45a0ae15a2b0550a814e2983d87a0f21e0340670ca1742e05b0b41642c0570ac0fc1e83c0680cc1903005e0881081f03c0740e01a),(recBits% 11 0xd0da1942e85508a0f41a82bc4786f0591b225a8b4968aac556aa9549e43c6780ca1912b055caa95429a52ca5149290518a28cc1963205c0b716c2b8560aa1522a0538a50f81e83c8780d01983205e0b816c2d0570ac1541f83e07a0f01b0350680cc1882f05c0b41102104007c0f01d03806c0d019)]
theorem table13_0 : correct roots z13.1 d13_0 k13_0 = true := by decide +kernel
theorem single13_0 : fast roots z13.1 z13.2 d13_0 k13_0 1 = true := by decide +kernel
def q13_0 := quick z13.1 z13.2 d13_0 k13_0 2
theorem step13_0_0 : (pairRows.take 40).all q13_0 = true := by decide +kernel
theorem step13_0_1 : ((pairRows.drop 40).take 40).all q13_0 = true := by decide +kernel
theorem step13_0_2 : (((pairRows.drop 40).drop 40).take 40).all q13_0 = true := by decide +kernel
theorem step13_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q13_0 = true := by decide +kernel
theorem double13_0 : fast roots z13.1 z13.2 d13_0 k13_0 2 = true := by
  change pairRows.all q13_0 = true
  apply joinRows 40 step13_0_0
  apply joinRows 40 step13_0_1
  apply joinRows 40 step13_0_2
  exact step13_0_3
theorem checked13_0 : check roots z13.1 z13.2 d13_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table13_0 single13_0 double13_0
theorem pass13 : certify roots z13.1 z13.2 d13_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked13_0,Bool.and_self]
  · decide +kernel
theorem ready13 : ready (base roots) (OddTwo.Small.colour z13.1) z13.2 := word lab tri pass13
def z14 : ℕ × Shade := ((recBits% 11 0x1c27482614c081501602302600a0540241444885101832244448810a212414510a11242244308510818828850094124240440620a4140270340600b015), 2)
def d14_0 : Data := ⟨![[(8, 7), (4, 6), (1, 8), (2, 0), (5, 1)], [(4, 8), (8, 0), (7, 6), (0, 4), (1, 1)], [(5, 0), (6, 4), (3, 5), (7, 1), (8, 6)], [(2, 1), (3, 0), (7, 4), (6, 3), (0, 5)]], ![[[18], [18, 36]], [[17], [258]], [[40], [192], [40, 192]], [[192]]]⟩
def k14_0 : Cache := ![(recBits% 11 0x343a86d0ba1342283d06788f0de13c1780c8d91321640b5169ad25a0ab155aaa55278cf09e0328648c81582ac554a714d294524a414728c514658ca1902d85a8b415a2ac550a814e2983e07b0f41e0340660c81782e8580ae1542003e07a0f01b0350660c81883005c0b41101f03c0740d819),(recBits% 11 0x68650aa1341e82bc4786f05e0324646c85902d45a6b45562ab552aa0f21e33c4784ca193324560ab9562aa550a694b294524a394628a330658c91902e05b0b51682b4560ab1542a4538a614a1f03d0790d019c330650ba1702d8570ac1001f83e07a0f01a8340660c81882f05c0841001f03c0740d019),(recBits% 11 0x686d0ca1542283d06a0af11e0324644c856a2d25a2b41562a9550790f19e232864cc91582ae558aa14d298528a494828e514658c91702dc5b0ae15a2b0558a915029c5307c0f61e0340670cc1943205e0ba1702d85a0b215c2b0550800fc1e83c06c0d4198320620c01702d0440840f81e03806c0d019),(recBits% 11 0xd0ea1b42e85507a0d415e0bc0648c85902d45a6b45682ac556aa0f21e23c2780ca192320560ab15529c530a594a28e518a28cc196328640b816e2d4570ad1582ac550a814e2985287c0f61e0340660ca1782e85c0b61682c0570ac1001f83e06c0d01903005e0b41082003e0700d81a)]
theorem table14_0 : correct roots z14.1 d14_0 k14_0 = true := by decide +kernel
theorem single14_0 : fast roots z14.1 z14.2 d14_0 k14_0 1 = true := by decide +kernel
def q14_0 := quick z14.1 z14.2 d14_0 k14_0 2
theorem step14_0_0 : (pairRows.take 40).all q14_0 = true := by decide +kernel
theorem step14_0_1 : ((pairRows.drop 40).take 40).all q14_0 = true := by decide +kernel
theorem step14_0_2 : (((pairRows.drop 40).drop 40).take 40).all q14_0 = true := by decide +kernel
theorem step14_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q14_0 = true := by decide +kernel
theorem double14_0 : fast roots z14.1 z14.2 d14_0 k14_0 2 = true := by
  change pairRows.all q14_0 = true
  apply joinRows 40 step14_0_0
  apply joinRows 40 step14_0_1
  apply joinRows 40 step14_0_2
  exact step14_0_3
theorem checked14_0 : check roots z14.1 z14.2 d14_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table14_0 single14_0 double14_0
theorem pass14 : certify roots z14.1 z14.2 d14_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked14_0,Bool.and_self]
  · decide +kernel
theorem ready14 : ready (base roots) (OddTwo.Small.colour z14.1) z14.2 := word lab tri pass14
def z15 : ℕ × Shade := ((recBits% 11 0x384a614c081302202302600a0d20a4044083906a0c302600a0910214424838a21422804909111218c2404608a0c41502604806c0a814), 1)
def d15_0 : Data := ⟨![[(7, 2), (6, 7), (8, 6), (3, 3), (0, 4)], [(2, 5), (3, 6), (8, 8), (6, 4), (4, 7)], [(7, 0), (4, 4), (2, 7), (8, 2), (1, 5)], [(1, 0), (5, 4), (0, 2), (7, 6), (8, 7)]], ![[], [[24], [24, 192]], [[20], [20, 34], [20, 258]], [[33], [34]]]⟩
def k15_0 : Cache := ![(recBits% 11 0x1a1d42e85508a0d415e23c3784c9191b22642b51692d1558aa9549e43c4780ca193324560ab9562a8538a694a29051ca28cc1943205c0b716a2d0570ad1582ac540a714c2943e07a0f21e0340670cc1943205e0ba1702d85a0b01582a84007c0f41a0330640bc1702d0440841001f03c06c0d019),(recBits% 11 0x343a86d0ba1542684506a0af11e13c1648c8d90b205a6b4968ad0558aad552a83c8788f09e0324644c81582ac554a714c294524a3145196328640b816e2d8570ad1582ac550a915029c530a50f61e0338660ca1742e05b0b41602b8550800fc1f0360680c81883005e0881081f03a0700d81a),(recBits% 11 0x343285d0aa1341e83505786f09e0b24646c8990ad45a6b49562ab554aa4f21e33c4784f0194324640ac1572aa550a694c296528a494828e518a28cc196324640b816e2d45a0ac1562a8548a814e2983e07b0f41e0340670ba1702d0590b015c2a84007a0f01a8340640c01782e05a0840f81e03a0700d019),(recBits% 11 0x686d0ca1742283505788f09e0bc0648c89902d45a4b45682ac554aa5541e43c6788f0194326644c81582ae558aa95429c530a5949290518a28cb1943205c0b61682b8568a91501f03d87a0f21e0340670cc1942f05d0b816c2c8560aa1001f83d0780d81a8340620c01702d0440841001f03a0700d019)]
theorem table15_0 : correct roots z15.1 d15_0 k15_0 = true := by decide +kernel
theorem single15_0 : fast roots z15.1 z15.2 d15_0 k15_0 1 = true := by decide +kernel
def q15_0 := quick z15.1 z15.2 d15_0 k15_0 2
theorem step15_0_0 : (pairRows.take 40).all q15_0 = true := by decide +kernel
theorem step15_0_1 : ((pairRows.drop 40).take 40).all q15_0 = true := by decide +kernel
theorem step15_0_2 : (((pairRows.drop 40).drop 40).take 40).all q15_0 = true := by decide +kernel
theorem step15_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q15_0 = true := by decide +kernel
theorem double15_0 : fast roots z15.1 z15.2 d15_0 k15_0 2 = true := by
  change pairRows.all q15_0 = true
  apply joinRows 40 step15_0_0
  apply joinRows 40 step15_0_1
  apply joinRows 40 step15_0_2
  exact step15_0_3
theorem checked15_0 : check roots z15.1 z15.2 d15_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table15_0 single15_0 double15_0
theorem pass15 : certify roots z15.1 z15.2 d15_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked15_0,Bool.and_self]
  · decide +kernel
theorem ready15 : ready (base roots) (OddTwo.Small.colour z15.1) z15.2 := word lab tri pass15
def batch : Palette := [z12, z13, z14, z15]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready12
  · exact ready13
  · exact ready14
  · exact ready15
end EFL13M33Three.QuadNine.OddFour.Cells.Y6.B12
