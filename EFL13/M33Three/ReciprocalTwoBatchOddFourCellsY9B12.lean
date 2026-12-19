module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B12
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

def z12 : ℕ × Shade := ((recBits% 11 0x69152092102602c04704e05c02204268290320528244885904184284450880c218029050094124238320620980c81802a0380680c), 2)
def d12_0 : Data := ⟨![[(8, 8), (4, 1), (5, 3), (6, 6), (2, 7)], [(6, 0), (7, 5), (1, 1), (3, 8), (8, 7)], [(6, 3), (3, 7), (8, 6), (0, 5), (5, 8)], [(5, 6), (8, 4), (7, 3), (4, 7), (2, 0)]], ![[], [[10], [66], [136]], [[257]], [[48], [6, 48], [48, 132]]]⟩
def k12_0 : Cache := ![(recBits% 11 0x68750da1942e84d08a0cab155aaa550a5d4b29551ca354628b514a2543a8650a650c91902ac554aa14e29852ca494728a3d0798f019832c648c815c2b4558aa1522a0530a50f81ec3c0670cc1902f05c0b41642c05707c0f41e03606a0d0198320620c01782e05a0840f81e03806c0d0190240440800f),(recBits% 11 0x686d0ba1542283d06a0aab15429852ca514728d514a254428750a650c9992322560ab9562aa538a59492905187a0f31e43c4780cc194324640ae15a2a8548a814e2983e07a0f21e0340670cc1902f05d0b61682c8570ac1542003e07a0f01b0330620bc1702d0440840f81e03a0700d81a0320480800f),(recBits% 11 0x1a1d43685d0aa13419562ab554aa14ba9652aa514728d518a2d4528950ca14ca193324644ac1572ac554a694c296524a39461e63c8788f0196328640ac1562a8538a614a1f03d87a0d0198328640bc1742d85a0ae1582a84007e0f01b0350680c81882f05a0881082003e0740d81a03204c0880f),(recBits% 11 0xd0ea1b43285509a11415562ab552aa14ba95528a3946a8a512a2143194324644c81572ac550a714d29852ca514929051ca31451e83c8660cb194324570ad1582ac540a714c1f03c8780cc1943205e0b816c2c8570ac1541f83e07a0d41a0330640c41802f05a0840f81e03806c0d0190260440800f)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x1c8148a90c9281701a02c04704e05c022142284105209226428828c1140228440870c61482804a092120228440520a0130240320580a80c), 2)
def d13_0 : Data := ⟨![[(8, 5), (6, 3), (2, 1), (1, 0), (0, 4)], [(3, 4), (7, 8), (6, 5), (8, 3), (5, 6)], [(5, 3), (8, 0), (7, 5), (4, 4), (3, 7)], [(5, 0), (4, 6), (7, 4), (6, 1), (2, 7)]], ![[[3], [66], [20, 66]], [], [], [[80], [80, 132]]]⟩
def k13_0 : Cache := ![(recBits% 11 0x1a1d43285d08a0f419562ab554aa55429852ea514728c516a2943a8650a650c91902b055caa14c294520a39451e83cc790f11e0330658c91902b8560ab15029c530a50f81ec3d0790f01a0338650bc1702d85a0b015c2a84007a0f01b0340640c01782e04407c0f01c0340640800f),(recBits% 11 0x343a8650aa1341e83505558aad5529852ca5146a8c514a254428750a650c9991320560ab95429c534a5949290518a28f31e43c4780cb194324568ab1542a0538a50f81ec3d0680ce1943205e0ba1702d85a0b215c2b0550800fc1f03d06c0d0198310600b81102104007c0f01c0360680c8130240440800f),(recBits% 11 0x68750da1942a84507a0aaad54aa8530a5d4aa8e51aa2d45289510a14ca192320560ab9562aa550a714c296528a494828e518a28f41e43c4658ca1922b8568ab1522a0538a60f41e43c0680ca1902e05b0b41642b85607e0f81e0350680cc1802e05a0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0x68750da1942e85508a0f41a82aac556aa55429752aa514728d514a2544286328648ab1552a8538a594a29251ca31451e83cc790cc194324570ad1582ac548a814e2983e07b0f41e0338660c81742e05a0b21602b85507e0f81e83606a0d0198320620c01782e05a0841001f03c0700d8190260440800f)]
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
def z14 : ℕ × Shade := ((recBits% 11 0x1c859069049192102e0338270088909a0a412820a11412804248410620a288508a011221c318520941202283104a0900d01902c0540a00c), 0)
def d14_0 : Data := ⟨![[(6, 8), (3, 5), (8, 2), (4, 1), (5, 4)], [(5, 1), (3, 6), (2, 5), (4, 3), (7, 2)], [(0, 5), (8, 7), (6, 4), (7, 1), (5, 6)], [(8, 5), (2, 1), (1, 4), (6, 2), (7, 3)]], ![[[24], [24, 34], [24, 257]], [[12]], [[65], [257], [65, 130]], [[66]]]⟩
def k14_0 : Cache := ![(recBits% 11 0x68750da1742283505556aa95429852ea594aa8e51aa3145a8a512a2143a8650a650c91912b055cab15529c534a614b292520a39461e43c4780cb194320568ab1542a0538a60f81e8330650c81782e05a0b21582a84007e0f01b0350680c81883005e0b41102104007c0f01d03806c0d0190260440800f),(recBits% 11 0xd0ea1b43285d0aa1342283d06a0aaad552a852ea554a28d518a2d4528850ea1942994324644c81582ae554aa14e29852ca514929051ca28f41e43c4660cb1942b4560ab1522a0538a60f81e83c0680ca1902f05b0b415c2b05507e0f01b0350680c81882f05a0881081e03a0700d01902604808810),(recBits% 11 0x343a86d0ca15426842ac552aa14c29652aa514728c514a2543a8632864cc81582ae554aa14e29a52ca514828c3cc790f11e032c650c815a2b0558aa15029c5307c0f61e83c8780d019c328640bc1742e05b0b21602b8560800fc1f03d0780d81a8340660c81883005e0b81082003e0780e81c03604c08810),(recBits% 11 0x68750da1742684506556aa55429752ca5146a8b514a2143a8650a650c9191320560ab154296528a494728c5147a0f31e43c4780cc196328648c815c2ac550a915029c530a50f81ec3d0790f01a0338640bc1742d8590ae1582a84007c0f01b0350660c81802f05c0b41102103c0740e01b03204c0900f)]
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
def z15 : ℕ × Shade := ((recBits% 11 0x390b20e40a454864840b80ae0910a0840e50489111220424841041843005188a112220430850c21802984a0640c01301902a0500700c), 2)
def d15_0 : Data := ⟨![[(6, 0), (4, 6), (0, 7), (8, 5), (7, 3)], [(8, 4), (3, 1), (2, 6), (7, 5), (5, 0)], [(6, 8), (7, 6), (3, 7), (4, 1), (8, 3)], [(1, 6), (8, 0), (6, 5), (5, 3), (2, 4)]], ![[[17]], [[12], [132], [9, 132]], [[24], [24, 129]], [[66], [66, 132]]]⟩
def k15_0 : Cache := ![(recBits% 11 0x1a1d43285d0aa1341a82aab554aa55429752ca5546a8c516a294428650a650c99922b055caa94d29852ca494828c3d0790f019832c650c91902b8568ab1542a4540a50f61e83c0680ce1983205e0ba1702d0590b01001f03d0780d81a8340660c41802e05a0881082003e0780e01a03204c0800f),(recBits% 11 0x343a86d0ca1742684507a0cab1552a852aa514728c514a2543a8650a650c9992322640ac1572aa550a714d29852ca514929051ca28f21e23c0658ca1902b4560ab1542a0530a50f81ec3d0780d019c328640bc1742e05b0b015c2b0550800f01a8340640c41802f0440840f81e03a0700d0190260440800f),(recBits% 11 0x686d0ca1742283d06a0aab155aa8530a5d4b29451ca3145289510a1cca192322560ab95529a530a594928e5187a0f21e23c0660cb1922b8568ab1542a4540a714a1e43c0680cc1942f05c0b61682c8570ac1542003f07a0f01b0350660c81883005c0b41102104007c0f01c0360680c8130240440800f),(recBits% 11 0x1a1d43686509a1141e82aac556aa954aa852ea594a28e51aa3145a89510a1d4328532864cc89902ae554aa14e296524a414628a3d0788f0198328648c815c2b0558a914e2983e07a0f21e0338660ca1902e85c0b61642c0570aa0fc1e83c06c0d41a03005e0b81682104007c0d81a03204c09010)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B12
