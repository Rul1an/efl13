module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B0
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

def z0 : ℕ × Shade := ((recBits% 11 0x721641a4320a08c108150260440680888910a204248250420728044c8510620a304600a3130218428840a41442804a090118190300540a41200d), 4)
def d0_0 : Data := ⟨![[(6, 5), (1, 0), (5, 2), (8, 8), (0, 3)], [(4, 8), (6, 3), (2, 2), (7, 1), (5, 6)], [(4, 2), (7, 5), (8, 0), (6, 7), (3, 3)], [(2, 6), (8, 1), (5, 5), (7, 2), (1, 8)]], ![[[3], [257], [3, 68]], [[48], [68], [80]], [[24], [136]], []]⟩
def k0_0 : Cache := ![(recBits% 11 0x6d25a1b4145a8ad14a1d43285507a0cab155aaa552aa14c29752ca554a28d518a2943a8650a650c9992322560ab15529c534a614828e518798f11e0330648c81502985287c0f61e83c0680ce198328640bc1742e0580ae1582a84007e0f81e83606a0d01903005e0b81681c0360640900f),(recBits% 11 0xda3b45686d0518a2f4528750da1942e85509a1141e83505558aa954aa8530a554a28e518a2944a8750c650c91582ae538a694c294520a39451e63c8658ca1922a0538a614a1f03d87a0f21a0338650bc1742e05b0b21602b8560800fc1e83c06a0d0198320620bc1702d03a0700d0190260480800f),(recBits% 11 0x3692d1da1b4145e8ad14a1d42e85509a11415552a8530a5d4b29451aa3145289510a1d42994324644ac1562aa550a714c296528a494728c514798f21e232c650c91902a4538a614a1ec3c8680cc1942f05d0b81642c0570ac0fc1f03c06a0d0198320600bc1702d03a0700d01902604808810),(recBits% 11 0xda4b476828c517a2d4368650aa1342282aac554aa55429852ca554628b514a1d4328532864cc91902ae558aa94d29852ca514929051ca30f41e63c4780cb192320548a814c2943e07b0f41e43c0680ce1983285d0b61682c8580ae1582a84007e0f41a8340660c41802f05a0740e01b0340440800f)]
theorem table0_0 : correct roots z0.1 d0_0 k0_0 = true := by decide +kernel
theorem single0_0 : fast roots z0.1 z0.2 d0_0 k0_0 1 = true := by decide +kernel
def q0_0 := quick z0.1 z0.2 d0_0 k0_0 2
theorem step0_0_0 : (pairRows.take 40).all q0_0 = true := by decide +kernel
theorem step0_0_1 : ((pairRows.drop 40).take 40).all q0_0 = true := by decide +kernel
theorem step0_0_2 : (((pairRows.drop 40).drop 40).take 40).all q0_0 = true := by decide +kernel
theorem step0_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q0_0 = true := by decide +kernel
theorem double0_0 : fast roots z0.1 z0.2 d0_0 k0_0 2 = true := by
  change pairRows.all q0_0 = true
  apply joinRows 40 step0_0_0
  apply joinRows 40 step0_0_1
  apply joinRows 40 step0_0_2
  exact step0_0_3
theorem checked0_0 : check roots z0.1 z0.2 d0_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table0_0 single0_0 double0_0
theorem pass0 : certify roots z0.1 z0.2 d0_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked0_0,Bool.and_self]
  · decide +kernel
theorem ready0 : ready (base roots) (OddTwo.Small.colour z0.1) z0.2 := word lab tri pass0
def z1 : ℕ × Shade := ((recBits% 11 0xe42c8148a90d2090704a08c0880c8850920a4128150214228244c851051822885089913021031050094124240470640c01581602a0500700c), 4)
def d1_0 : Data := ⟨![[(8, 3), (7, 1), (0, 6), (4, 0), (5, 5)], [(3, 1), (6, 3), (1, 2), (2, 0), (7, 7)], [(4, 3), (7, 8), (8, 2), (1, 0), (6, 1)], [(8, 0), (5, 7), (2, 2), (6, 5), (3, 3)]], ![[[33], [129], [48, 129]], [[136], [68, 136]], [[258], [17, 258], [129, 258]], [[12], [12, 288]]]⟩
def k1_0 : Cache := ![(recBits% 11 0x368ed15a1a3145e8ad0ea1b43284d08a0cab155aaa550a614ba96528a3946a8a512a20ca191320560ab9562aa550a714d29852ca5149290518a28f21e23c0658c91902a05287c0f41e43c0680cc1902f05c0b61682c8560aa0fc1f03d0780d81a8340660c81882e05a0740e01a0320480800f),(recBits% 11 0x1b4968ed15a1b414628b515a2943a86d0ba1342283d06a0aaad54a9652aa5146a8b514a2143a8532864cc91902b0558aa14e29a528a494828a3d0798f11e0330658ca1922a4540a714c1f03d87a0f21a0330650ba16c2d0590b015c2b0550800f81e83606a0cc1882f05c06c0d0190260480800f),(recBits% 11 0x1b4968ed0518a2f4568a50ba1542684506a0aab155aa8530a5d4b29451ca3145289510a1cc999232255cab15429852ca514828c5147a0f31e2330658ca192320540a714c2943e07b0f41e4338660ca1782e05b0b21602b84007e0f81e83c06c0d01903105e0b81681d03806c0d0190260440800f),(recBits% 11 0x3692d1da2a3145e8ad0ea1b43285d09a1141e832ab552aa14c29752aa514728d518a2d4528850ea1942994324644c81582aa550a714c296528a494628a3d0798f0196328640a915029c5287b0f41e43c0680ce1943205e0ba1702d0590b015c2b05507a0f01a8340660c81802f05c0740e0190260440800f)]
theorem table1_0 : correct roots z1.1 d1_0 k1_0 = true := by decide +kernel
theorem single1_0 : fast roots z1.1 z1.2 d1_0 k1_0 1 = true := by decide +kernel
def q1_0 := quick z1.1 z1.2 d1_0 k1_0 2
theorem step1_0_0 : (pairRows.take 40).all q1_0 = true := by decide +kernel
theorem step1_0_1 : ((pairRows.drop 40).take 40).all q1_0 = true := by decide +kernel
theorem step1_0_2 : (((pairRows.drop 40).drop 40).take 40).all q1_0 = true := by decide +kernel
theorem step1_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q1_0 = true := by decide +kernel
theorem double1_0 : fast roots z1.1 z1.2 d1_0 k1_0 2 = true := by
  change pairRows.all q1_0 = true
  apply joinRows 40 step1_0_0
  apply joinRows 40 step1_0_1
  apply joinRows 40 step1_0_2
  exact step1_0_3
theorem checked1_0 : check roots z1.1 z1.2 d1_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table1_0 single1_0 double1_0
theorem pass1 : certify roots z1.1 z1.2 d1_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked1_0,Bool.and_self]
  · decide +kernel
theorem ready1 : ready (base roots) (OddTwo.Small.colour z1.1) z1.2 := word lab tri pass1
def z2 : ℕ × Shade := ((recBits% 11 0x1c8548a9048382504604c05808e0110a20426829049422825008590620a2885089a132260428630a4140248480880c4130250480580700c), 0)
def d2_0 : Data := ⟨![[(5, 5), (6, 3), (1, 4), (7, 2), (2, 1)], [(5, 3), (6, 4), (1, 1), (7, 7), (0, 8)], [(3, 4), (4, 6), (7, 5), (8, 1), (6, 2)], [(3, 1), (2, 3), (4, 2), (5, 4), (8, 7)]], ![[], [[66], [66, 136]], [], [[12], [12, 288]]]⟩
def k2_0 : Cache := ![(recBits% 11 0x6d25a3b456868bd16a2b4528750ba1542684507a0aab1552a852ca554a28e516a2944a8750ca14ca193324640ab9562a8538a694a292520a39451e83cc790f119832c650c915229c5307c0f61e83c8780ce1983285e0ba1682c0570ac1541f03d0780d81a8330640c41802f05c0b40e01a03204c09010),(recBits% 11 0x368ed15a1a3145e8b515a2943a86d0ba1542283d06558aa954a9652aa514728b514a1d43285328648c81582ae558aa14d294520a39451e83cc790f119832c650c915029c5307b0f41e43c0680ce198328640bc1742d8580ac1542003f07c0f41e03606a0cc1902f05c0b40e01b0320480800f),(recBits% 11 0xda4b45686d0518a2d4528650ba1542683d06a0aab155aa9530a5d4aa9451ca3545289510a1942993324640ab9562aa550a694c296528a414728a3d0798f21e0330658ca15029c530a50f81ec3d0680ce1902f05d0b81682c8570aa0fc1f03d06c0d41a0330620c01782e03a0700d81a0260480800f),(recBits% 11 0x1b45686d0517a2d45286d0ba1542283d05558aad5529852ea594a28e51aa3145a8a512a2143a8650a64cc89902b055cab15429c534a614b294524a414728c5147a0f11e0330650c91522985287c0f61e4340670c81782e85a0b21602b04007e0d81a8340660c01782e03a06c0c8130240440800f)]
theorem table2_0 : correct roots z2.1 d2_0 k2_0 = true := by decide +kernel
theorem single2_0 : fast roots z2.1 z2.2 d2_0 k2_0 1 = true := by decide +kernel
def q2_0 := quick z2.1 z2.2 d2_0 k2_0 2
theorem step2_0_0 : (pairRows.take 40).all q2_0 = true := by decide +kernel
theorem step2_0_1 : ((pairRows.drop 40).take 40).all q2_0 = true := by decide +kernel
theorem step2_0_2 : (((pairRows.drop 40).drop 40).take 40).all q2_0 = true := by decide +kernel
theorem step2_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q2_0 = true := by decide +kernel
theorem double2_0 : fast roots z2.1 z2.2 d2_0 k2_0 2 = true := by
  change pairRows.all q2_0 = true
  apply joinRows 40 step2_0_0
  apply joinRows 40 step2_0_1
  apply joinRows 40 step2_0_2
  exact step2_0_3
theorem checked2_0 : check roots z2.1 z2.2 d2_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table2_0 single2_0 double2_0
theorem pass2 : certify roots z2.1 z2.2 d2_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked2_0,Bool.and_self]
  · decide +kernel
theorem ready2 : ready (base roots) (OddTwo.Small.colour z2.1) z2.2 := word lab tri pass2
def z3 : ℕ × Shade := ((recBits% 11 0x721641c814824141282102604405706889102104145088891020c4106089a132214420610c01282404608a0cc1482604a0900b00c), 0)
def d3_0 : Data := ⟨![[(5, 1), (6, 2), (1, 7), (3, 6), (8, 8)], [(1, 8), (7, 6), (6, 7), (4, 1), (3, 4)], [(2, 7), (5, 5), (8, 6), (4, 8), (7, 2)], [(0, 8), (6, 6), (7, 3), (2, 2), (5, 7)]], ![[[10], [10, 288]], [[80], [130]], [[48], [260], [48, 260]], [[33], [68], [9, 68]]]⟩
def k3_0 : Cache := ![(recBits% 11 0x1b4768ad0d17a2d4568a50da1742a84507a0aab1552a9550a614ba9652aa3946a8b514a254428750ca14ca193324640ac1572ac550a714d294524a414728a3d0798f2198328648a915029c5307c0f41e43c0680ce198328640bc1742d85a0b215c2b05507c0f41e0360640c41702d03a0700d81a03204c09010),(recBits% 11 0xda3b45686d0518a2f45a8ad14a1d4368650ba1342283d06a0aaad552a8530a594a28d518a254428750a644c81582ae554aa14e29a52ca494828c5147a0f21e23c0658ca192320548a814e2985287a0f21e0340660ca1902f05c0b61642b85507e0f81e8350680cc1802e05a0700d81a03204c08810),(recBits% 11 0x6d25a3b414628bd0ea1b42e85508a0d41555aaa550a5d4b29551aa3145a8a510a1d43285328648c89902b055cab15529c534a614b294524a414728a3c8780cc196328640a915029c5287c0f41e43c0680cc1942f05c0b41642b0550800f81e8350680cc190310600bc1701d03806c0d0130240440800f),(recBits% 11 0x1b4768ad0da0a3145a8ad14a1d43685d0aa1341e832ac556aa55429852aa514728d516a2944a8850c650c9992320560aa14e29a530a514929051c790f11e032c650c91902a05307c0f61e43c0680cc1943205e0ba1702d85a0b21602b84007c0f41b0340660c81802f05c0740d81a02604808810)]
theorem table3_0 : correct roots z3.1 d3_0 k3_0 = true := by decide +kernel
theorem single3_0 : fast roots z3.1 z3.2 d3_0 k3_0 1 = true := by decide +kernel
def q3_0 := quick z3.1 z3.2 d3_0 k3_0 2
theorem step3_0_0 : (pairRows.take 40).all q3_0 = true := by decide +kernel
theorem step3_0_1 : ((pairRows.drop 40).take 40).all q3_0 = true := by decide +kernel
theorem step3_0_2 : (((pairRows.drop 40).drop 40).take 40).all q3_0 = true := by decide +kernel
theorem step3_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q3_0 = true := by decide +kernel
theorem double3_0 : fast roots z3.1 z3.2 d3_0 k3_0 2 = true := by
  change pairRows.all q3_0 = true
  apply joinRows 40 step3_0_0
  apply joinRows 40 step3_0_1
  apply joinRows 40 step3_0_2
  exact step3_0_3
theorem checked3_0 : check roots z3.1 z3.2 d3_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table3_0 single3_0 double3_0
theorem pass3 : certify roots z3.1 z3.2 d3_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked3_0,Bool.and_self]
  · decide +kernel
theorem ready3 : ready (base roots) (OddTwo.Small.colour z3.1) z3.2 := word lab tri pass3
def batch : Palette := [z0, z1, z2, z3]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B0

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B4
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

def z4 : ℕ × Shade := ((recBits% 11 0xe42c8390290d2090104a05c06808e0d09211412818a1140220414610a1134260310610a2120228440660a81201602a0500700d), 1)
def d4_0 : Data := ⟨![[(5, 7), (6, 4), (1, 3), (8, 2), (0, 8)], [(3, 5), (8, 6), (4, 0), (5, 3), (6, 7)], [(7, 5), (3, 7), (6, 6), (2, 3), (8, 0)], [(7, 3), (2, 0), (4, 8), (1, 7), (5, 6)]], ![[[65], [258], [48, 258]], [[24], [80]], [[132], [136]], [[132], [132, 258]]]⟩
def k4_0 : Cache := ![(recBits% 11 0x6d25a2b434628b514a1742a83d06a0aab155aaa552aa14c29752ca554a28e516a294428750a650c9992320560ab9562a8538a694a28e5147a0f31e4330650c915029c5307c0f61e83c8780d0198328640bc1742d85a0b01582a83f07c0f41e03606a0c81802f05c0b40e01b0340480800f),(recBits% 11 0x6d25a2b414628bd16a2943a86d0ca1542684507558aad54a9852ea594a28e51aa3145a8a512a2143a8650a64cc89572ac554aa14d296528a414728c5147a0f11e0330650c91522985287c0f61a0338650c81782e85b0b41642b0550800fc1f03d06c0d41a0330620c01782e03806c0d0190260480880f),(recBits% 11 0x6d1da2b436828b515a294368650ba1542283d06556aa94c29551ca354628b512a2143a8632864cc89582aa550a694b294524a414628a3d0798f21e23c0660cb194320540a714c2943e07b0f01a0330650c81782e85c0b61682c8570ac1542003e0780d81a8340640c41802f05a0740d8190260480800f),(recBits% 11 0x1b4768ad0da0a3145e8b514a1d42e85509a1141e83505558aad5529752ca394628b512a2143a8632864cc89902b055cab15429c530a514929051ca31451e63c4780cb194324640a814e2943d8790f01a0338640bc16c2d0590b01582003f0780d81a0330640c41802f05c0b40e81b0320440800f)]
theorem table4_0 : correct roots z4.1 d4_0 k4_0 = true := by decide +kernel
theorem single4_0 : fast roots z4.1 z4.2 d4_0 k4_0 1 = true := by decide +kernel
def q4_0 := quick z4.1 z4.2 d4_0 k4_0 2
theorem step4_0_0 : (pairRows.take 40).all q4_0 = true := by decide +kernel
theorem step4_0_1 : ((pairRows.drop 40).take 40).all q4_0 = true := by decide +kernel
theorem step4_0_2 : (((pairRows.drop 40).drop 40).take 40).all q4_0 = true := by decide +kernel
theorem step4_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q4_0 = true := by decide +kernel
theorem double4_0 : fast roots z4.1 z4.2 d4_0 k4_0 2 = true := by
  change pairRows.all q4_0 = true
  apply joinRows 40 step4_0_0
  apply joinRows 40 step4_0_1
  apply joinRows 40 step4_0_2
  exact step4_0_3
theorem checked4_0 : check roots z4.1 z4.2 d4_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4_0 single4_0 double4_0
theorem pass4 : certify roots z4.1 z4.2 d4_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked4_0,Bool.and_self]
  · decide +kernel
theorem ready4 : ready (base roots) (OddTwo.Small.colour z4.1) z4.2 := word lab tri pass4
def z5 : ℕ × Shade := ((recBits% 11 0x721641a4320209c0a80d011c0b8044084505a062244208310520830c510a11402684c0620a01282484808a1101482804e0580a80d), 1)
def d5_0 : Data := ⟨![[(8, 3), (7, 7), (1, 0), (3, 6), (6, 5)], [(6, 6), (5, 2), (2, 7), (4, 5), (8, 0)], [(7, 0), (5, 6), (3, 5), (8, 7), (6, 8)], [(1, 6), (7, 5), (4, 2), (2, 3), (5, 4)]], ![[[10], [10, 65]], [[80], [40, 80], [80, 132]], [[40], [40, 80], [40, 130]], [[132], [132, 258]]]⟩
def k5_0 : Cache := ![(recBits% 11 0x6d25a3b456868c517a2d4568750da1742283d06558aa95429852ea594a28e51aa2944a8850ea14c999132055cab1552a8534a594a29051ca28f41e63c8788f0198328640a91502985287c0f41e43c0680ce198328640bc1742d0590b015c2b04007a0f01b0330620bc1702d03a06c0d0190260480800f),(recBits% 11 0x6d1da2b4145e8ad14a1b43285d0aa0f41a82aac556aa954aa8530a5d4a28e51aa3145a8a512a2143a8650a648c89582ae554a714d29852ca494828c3d0790f019832c640a814e2943e07a0f21e0340650c81782d85a0b215c2b05507e0f41e03606a0d0198320620c01782e05a0740e01a0260480880f),(recBits% 11 0x6d25a2b4145a8ad14a1d43285d0aa1341a82aac556aa54c29752ca5546a8c516a254428750c64cc91912ae558aa95429a530a594a28e518a28f31e43c0660c81522a05387c0f61e43c0680ce198328640bc1702d85a0b21602b8560aa1001f83d06c0d4198320600b81681d03806c0c8130240440800f),(recBits% 11 0x1b4768ad0da0a3145a8ad14a1b43285d09a1141e82aac556aa954298528a3946a8c510a1d42994326644c81562aa550a714d29852ca494828e518a28f31e23c0658ca192320540a714c2943d8790f01a0328640bc1742d8590ac1542003e07a0f01b0340660c41802f05c0b40e81b03404c09010)]
theorem table5_0 : correct roots z5.1 d5_0 k5_0 = true := by decide +kernel
theorem single5_0 : fast roots z5.1 z5.2 d5_0 k5_0 1 = true := by decide +kernel
def q5_0 := quick z5.1 z5.2 d5_0 k5_0 2
theorem step5_0_0 : (pairRows.take 40).all q5_0 = true := by decide +kernel
theorem step5_0_1 : ((pairRows.drop 40).take 40).all q5_0 = true := by decide +kernel
theorem step5_0_2 : (((pairRows.drop 40).drop 40).take 40).all q5_0 = true := by decide +kernel
theorem step5_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q5_0 = true := by decide +kernel
theorem double5_0 : fast roots z5.1 z5.2 d5_0 k5_0 2 = true := by
  change pairRows.all q5_0 = true
  apply joinRows 40 step5_0_0
  apply joinRows 40 step5_0_1
  apply joinRows 40 step5_0_2
  exact step5_0_3
theorem checked5_0 : check roots z5.1 z5.2 d5_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table5_0 single5_0 double5_0
theorem pass5 : certify roots z5.1 z5.2 d5_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked5_0,Bool.and_self]
  · decide +kernel
theorem ready5 : ready (base roots) (OddTwo.Small.colour z5.1) z5.2 := word lab tri pass5
def z6 : ℕ × Shade := ((recBits% 11 0x1c8548a90c829010460840980888509210416819029412804448510820c414820c11462684c89810a2102905109011c180290500981200e), 2)
def d6_0 : Data := ⟨![[(6, 8), (8, 7), (7, 1), (5, 6), (2, 4)], [(8, 0), (1, 6), (4, 7), (3, 4), (5, 1)], [(4, 5), (2, 8), (6, 1), (7, 7), (5, 4)], [(1, 0), (6, 4), (3, 7), (8, 8), (7, 3)]], ![[], [[18], [24]], [[132]], [[10], [130], [65, 130]]]⟩
def k6_0 : Cache := ![(recBits% 11 0x1b4968ad0517a2d4528750da1942a84d08a0aab155aa9550a5d4aa9451ca3545a8950ca14ca193324644ab9562aa538a694c296524a41471e83c8788f0198328648a914e2985287c0f61e83c8780cc1943205e0ba16c2d0590b015c2b03f07a0f01b0350680cc190310600bc1702d03806c0d0190240440800f),(recBits% 11 0xda3b456868c517a2d4568750da1942283d06558aa954aa8530a5d4b295528a3946a8c514a254428750a650c9991320560ab9562aa550a714d298528a494828c514798f11e0328648c815029c530a50f81e4340670c81742d0590b01582a83e07a0f01b0340640c41782e05a0740e01b03404c0880f),(recBits% 11 0x1b4768ad0d18a2f45a8a50ea1b43285d0aa1342283505558aa954aa8530a594728c514a2543a8650a650c99912b055caa14e29a52ca494628a3cc790f1196328640a814e2985287c0f61e83c8680ce1982f05d0b61642c0570800fc1e03606a0d0198320620c01782e03a0700d8190240440800f),(recBits% 11 0xda4b45686d0516a2b4528750ca1742683d06a0aaad54aa852ea594aa94518a2d4428750ca14c9992320560ab9562a8538a694c292520a28f41e63c8788f0198324640a814e2985287c0f61e4340670cc1943205e0ba1702d8590ae1582a84007e0f41e0350660c41802e05a0740e01b03404c09011)]
theorem table6_0 : correct roots z6.1 d6_0 k6_0 = true := by decide +kernel
theorem single6_0 : fast roots z6.1 z6.2 d6_0 k6_0 1 = true := by decide +kernel
def q6_0 := quick z6.1 z6.2 d6_0 k6_0 2
theorem step6_0_0 : (pairRows.take 40).all q6_0 = true := by decide +kernel
theorem step6_0_1 : ((pairRows.drop 40).take 40).all q6_0 = true := by decide +kernel
theorem step6_0_2 : (((pairRows.drop 40).drop 40).take 40).all q6_0 = true := by decide +kernel
theorem step6_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q6_0 = true := by decide +kernel
theorem double6_0 : fast roots z6.1 z6.2 d6_0 k6_0 2 = true := by
  change pairRows.all q6_0 = true
  apply joinRows 40 step6_0_0
  apply joinRows 40 step6_0_1
  apply joinRows 40 step6_0_2
  exact step6_0_3
theorem checked6_0 : check roots z6.1 z6.2 d6_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table6_0 single6_0 double6_0
theorem pass6 : certify roots z6.1 z6.2 d6_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked6_0,Bool.and_self]
  · decide +kernel
theorem ready6 : ready (base roots) (OddTwo.Small.colour z6.1) z6.2 := word lab tri pass6
def z7 : ℕ × Shade := ((recBits% 11 0x390291c828250460840a81101a02b82700889092114168150214222244085109210410610c1180284500990c41842484808a0c81802604a0900b80e), 3)
def d7_0 : Data := ⟨![[(7, 0), (1, 1), (5, 6), (3, 2), (0, 5)], [(3, 1), (6, 0), (4, 5), (7, 7), (8, 2)], [(6, 2), (5, 8), (1, 6), (8, 0), (2, 1)], [(4, 8), (7, 2), (5, 1), (2, 4), (6, 6)]], ![[[10], [33], [10, 257]], [], [], [[80], [132], [48, 132]]]⟩
def k7_0 : Cache := ![(recBits% 11 0x6d25a3b436828c517a2d4568a50da1942a84506a0aab1552a9530a5d4aa8e51aa314428750c650c9992322640ac1572ac554aa14e29a530a514828e5147a0f31e23c0660c91902a05307c0f21e0340670cc1942f05d0b81682b8560aa0f81e83c06c0d01782e05a0700d81a0320480880f),(recBits% 11 0xda3b45686d0516a2b45286d0ba1542283d06a0aab1552a9530a594aa9451ca3145a8a512a1d4328532864cc81582ae558aa14e298528a494828e3d0788f019832c650c91522a0538a50f81ec3c8680ce1902f05d0b61682c0560aa1001f83d06c0d41a03105e0b80e81c0360680c8130240440800f),(recBits% 11 0x6d25a2b4145a8ad14a1d42e85509a0d415562ab554aa55429752aa514728d514a254428750ca14ca193324644ab9562aa538a694b29051ca30f41e63c8780cc196328640a914e2943e07b0f21e0330650c81782e85b0b41642c0570ac0fc1f03d0780d8198320620c01782e05a0700d8190260480800f),(recBits% 11 0xda4b436828c516a2b4528750da1942e85508a0f41a82aac554aa14b29451ca3546289510a1d42992322558aa95429a530a594a290518a28f41e63c4660cb192320548a814c2943d87a0f21a0330650bc1742e05b0b21602b84007c0f41e03606a0d0198320620c01782e05a0740d81a0260440800f)]
theorem table7_0 : correct roots z7.1 d7_0 k7_0 = true := by decide +kernel
theorem single7_0 : fast roots z7.1 z7.2 d7_0 k7_0 1 = true := by decide +kernel
def q7_0 := quick z7.1 z7.2 d7_0 k7_0 2
theorem step7_0_0 : (pairRows.take 40).all q7_0 = true := by decide +kernel
theorem step7_0_1 : ((pairRows.drop 40).take 40).all q7_0 = true := by decide +kernel
theorem step7_0_2 : (((pairRows.drop 40).drop 40).take 40).all q7_0 = true := by decide +kernel
theorem step7_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q7_0 = true := by decide +kernel
theorem double7_0 : fast roots z7.1 z7.2 d7_0 k7_0 2 = true := by
  change pairRows.all q7_0 = true
  apply joinRows 40 step7_0_0
  apply joinRows 40 step7_0_1
  apply joinRows 40 step7_0_2
  exact step7_0_3
theorem checked7_0 : check roots z7.1 z7.2 d7_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table7_0 single7_0 double7_0
theorem pass7 : certify roots z7.1 z7.2 d7_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked7_0,Bool.and_self]
  · decide +kernel
theorem ready7 : ready (base roots) (OddTwo.Small.colour z7.1) z7.2 := word lab tri pass7
def batch : Palette := [z4, z5, z6, z7]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready4
  · exact ready5
  · exact ready6
  · exact ready7
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B4

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B8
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

def z8 : ℕ × Shade := ((recBits% 11 0xe43a4320a0941081302203405808e05c0222442881052042845008810a212420610c11802684c8861081802904608a0cc1502804c0540a00d), 0)
def d8_0 : Data := ⟨![[(3, 3), (7, 6), (2, 2), (1, 1), (5, 8)], [(8, 1), (1, 8), (6, 4), (3, 6), (4, 2)], [(6, 6), (5, 1), (4, 3), (7, 2), (0, 8)], [(5, 2), (2, 7), (6, 8), (7, 5), (8, 6)]], ![[[12], [12, 129], [12, 130]], [[24], [24, 66], [24, 130]], [[17], [129], [80, 129]], [[260]]]⟩
def k8_0 : Cache := ![(recBits% 11 0x6d1da2b436828c517a2b4528750ca1742684507a0d415562ab554a614ba9451ca314528950ea14ca193324644c81582aa550a714c296528a494828e518a28f31e43c4780cb194324540a714c2943e07a0f21a0338650c81782e05b0b41642c0570aa0fc1e8360680cc1883005e0b80e81c03404c0800f),(recBits% 11 0x1b4968ed0d18a2f45a8ad0ea1b43284d08a0f419562aa552aa14c29752ca554a28e51aa2944a8850ea18c9991320560ab95529c534a5149290518a28f31e43c4780cc194324640a915029c530a50f41e4338650c81742e05a0ae1582a84007c0f01b0340640c41702d03a0700d81a0320480880f),(recBits% 11 0x6d25a3b456828c517a2d4568a50ea1b42e85508a0f41a82aac554aa55429852ca554a28e518a2d4528750a650c99912b055cab14e29a530a594828e5187a0f31e0330658ca1902a0538a50f81ec3c0680ce1943205e0ba16c2d0580ac0fc1f03d0780d81a8340660c81802f05c0b40e01a0320440800f),(recBits% 11 0x368ed15a1a2d45286d0ca1742a84507a0aab1552a8530a594a28e518a2d4528950ea1942994322640ac1572a8538a694a292520a31451e83cc790cc196328648a914e2983e07b0f41e43c0680ce1983205e0ba1702d85a0b015c2b0550800fc1e0360680cc190310600bc1702d03a0700d81902604808810)]
theorem table8_0 : correct roots z8.1 d8_0 k8_0 = true := by decide +kernel
theorem single8_0 : fast roots z8.1 z8.2 d8_0 k8_0 1 = true := by decide +kernel
def q8_0 := quick z8.1 z8.2 d8_0 k8_0 2
theorem step8_0_0 : (pairRows.take 40).all q8_0 = true := by decide +kernel
theorem step8_0_1 : ((pairRows.drop 40).take 40).all q8_0 = true := by decide +kernel
theorem step8_0_2 : (((pairRows.drop 40).drop 40).take 40).all q8_0 = true := by decide +kernel
theorem step8_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q8_0 = true := by decide +kernel
theorem double8_0 : fast roots z8.1 z8.2 d8_0 k8_0 2 = true := by
  change pairRows.all q8_0 = true
  apply joinRows 40 step8_0_0
  apply joinRows 40 step8_0_1
  apply joinRows 40 step8_0_2
  exact step8_0_3
theorem checked8_0 : check roots z8.1 z8.2 d8_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table8_0 single8_0 double8_0
theorem pass8 : certify roots z8.1 z8.2 d8_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked8_0,Bool.and_self]
  · decide +kernel
theorem ready8 : ready (base roots) (OddTwo.Small.colour z8.1) z8.2 := word lab tri pass8
def z9 : ℕ × Shade := ((recBits% 11 0xe42c8348a904819010460540981101dc1a2144084904205284504a0110212414820c0144284500860c214c248480640c41502402c0500700d), 1)
def d9_0 : Data := ⟨![[(6, 0), (1, 5), (0, 7), (3, 8), (5, 6)], [(6, 4), (8, 0), (4, 5), (7, 7), (5, 2)], [(2, 3), (4, 4), (1, 8), (7, 0), (5, 5)], [(3, 0), (7, 5), (6, 6), (8, 4), (2, 7)]], ![[[3], [40], [40, 66]], [[80], [80, 260], [80, 288]], [[18], [20], [132]], [[12], [132]]]⟩
def k9_0 : Cache := ![(recBits% 11 0x368ed15a1b414628bd16a2b4528750da1542683505558aa954aa8530a5d4b295528a3946a8c514a254428650a650c99912b055cab15529c534a6149290518798f21e23c0648c81502985287c0f41e43c0680cc1943205e0ba1702d0590b01581f03d0780d81a0320620b81681d0380640900f),(recBits% 11 0x6d1da2b4145e8b514a1d43285509a1141e82aac554aa55429852ca554728c516a2943a8650a650c89582ae558aa94d29852ca494828e518798f11e0328648c815029c5307b0f21e0340670ca1902f05d0b61682c8580aa1001f83e07a0f01b0350680cc1883005e0b81681d0380680c8130240440800f),(recBits% 11 0x368ed15a1a3145e8b515a1d43685d0aa1342283505558aa954a9852ca3945a8a512a1d4328532864cc91902b055cab15529c534a594a292520a39461e63c8780cb194324640a814e2943e07b0f41e0340670bc1742c8570aa1001f83e07a0d81a8320620c01782e05a0700d81a0260480800f),(recBits% 11 0x6d25a2b436828b515a2943285d0aa1341e83505558aad55296528a3946a8c514a254428750a64cc89902ae554aa14e29a52ca5149290518a28f41e63c8788f0196328648a914e2985287c0f61e83c8670cc1943205e0ba1702d85a0b21602b85607e0f41b0340660c41802f05c0700d8190260480800f)]
theorem table9_0 : correct roots z9.1 d9_0 k9_0 = true := by decide +kernel
theorem single9_0 : fast roots z9.1 z9.2 d9_0 k9_0 1 = true := by decide +kernel
def q9_0 := quick z9.1 z9.2 d9_0 k9_0 2
theorem step9_0_0 : (pairRows.take 40).all q9_0 = true := by decide +kernel
theorem step9_0_1 : ((pairRows.drop 40).take 40).all q9_0 = true := by decide +kernel
theorem step9_0_2 : (((pairRows.drop 40).drop 40).take 40).all q9_0 = true := by decide +kernel
theorem step9_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q9_0 = true := by decide +kernel
theorem double9_0 : fast roots z9.1 z9.2 d9_0 k9_0 2 = true := by
  change pairRows.all q9_0 = true
  apply joinRows 40 step9_0_0
  apply joinRows 40 step9_0_1
  apply joinRows 40 step9_0_2
  exact step9_0_3
theorem checked9_0 : check roots z9.1 z9.2 d9_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table9_0 single9_0 double9_0
theorem pass9 : certify roots z9.1 z9.2 d9_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked9_0,Bool.and_self]
  · decide +kernel
theorem ready9 : ready (base roots) (OddTwo.Small.colour z9.1) z9.2 := word lab tri pass9
def z10 : ℕ × Shade := ((recBits% 11 0x720e40a4120a40c8081501dc138144484d05209410819021422244408590620a410510a0132218318520a2128240440640c41802502a0500700d), 4)
def d10_0 : Data := ⟨![[(7, 2), (6, 0), (5, 3), (4, 7), (1, 1)], [(6, 2), (7, 0), (8, 5), (5, 1), (3, 3)], [(6, 3), (2, 1), (8, 2), (3, 6), (5, 8)], [(8, 6), (1, 3), (0, 0), (4, 2), (7, 1)]], ![[[48], [130], [48, 130]], [[40]], [], [[3], [17]]]⟩
def k10_0 : Cache := ![(recBits% 11 0x6d25a1b414628bd16a294368650ba1542684507a0d415562ab554aa54c29752ca554628b512a2143a86328648c81582ae558aa14d298528a494728a3d0780cc196324640a91502985287c0f41e43c0680cc1943205c0b61682b8560aa1001f03d0780d41a0320620c01782e03a0700d0190240440800f),(recBits% 11 0x1b49686d0518a2f4528750da1742a84d08a0d41555aaa550a614ba96528a3946a8c514a254428532864cc91912b055caa94e29a530a594929051ca30f41e43c0648c815229c530a50f61e83c8780d019c330650c81782e85b0b41642b8560aa0fc1f03d0780d41a0320600bc1701c0360680c8130240440800f),(recBits% 11 0x368ed0da0a3145e8a50ea1b42e85508a0d415562aa552aa14ba96528a3946a8c516a2944a8850ea1942994326648c89582ae558a694c296524a414728c3cc790f11e0328648c815029c530a50f41e43c0680cc1902f05d0b816c2d0590b015c2a84007c0f01b0340660c81882e05a0740e01b0260440800f),(recBits% 11 0x1b4968ed15a1a3145e8ad0ea1b43284d08a0caad552a9550a5d4b295528a354628a510a1942994324644c81582ae558aa95429c534a614a292520a31451e83c4780cc196328648c81522a0530a50f81e83c8780d01983285e0b81682b0550800fc1f03d0780d81a8320620b81681d03806409812)]
theorem table10_0 : correct roots z10.1 d10_0 k10_0 = true := by decide +kernel
theorem single10_0 : fast roots z10.1 z10.2 d10_0 k10_0 1 = true := by decide +kernel
def q10_0 := quick z10.1 z10.2 d10_0 k10_0 2
theorem step10_0_0 : (pairRows.take 40).all q10_0 = true := by decide +kernel
theorem step10_0_1 : ((pairRows.drop 40).take 40).all q10_0 = true := by decide +kernel
theorem step10_0_2 : (((pairRows.drop 40).drop 40).take 40).all q10_0 = true := by decide +kernel
theorem step10_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q10_0 = true := by decide +kernel
theorem double10_0 : fast roots z10.1 z10.2 d10_0 k10_0 2 = true := by
  change pairRows.all q10_0 = true
  apply joinRows 40 step10_0_0
  apply joinRows 40 step10_0_1
  apply joinRows 40 step10_0_2
  exact step10_0_3
theorem checked10_0 : check roots z10.1 z10.2 d10_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table10_0 single10_0 double10_0
theorem pass10 : certify roots z10.1 z10.2 d10_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked10_0,Bool.and_self]
  · decide +kernel
theorem ready10 : ready (base roots) (OddTwo.Small.colour z10.1) z10.2 := word lab tri pass10
def z11 : ℕ × Shade := ((recBits% 11 0x34824148082304205c06704e05c022244084904a0428442484106208304508a0134264438620c21402504808a1101982a02a0380680c), 3)
def d11_0 : Data := ⟨![[(1, 0), (6, 8), (3, 7), (8, 6), (5, 4)], [(8, 2), (0, 6), (5, 1), (2, 7), (7, 8)], [(4, 7), (6, 6), (2, 5), (3, 2), (1, 1)], [(8, 7), (7, 6), (5, 0), (6, 2), (4, 8)]], ![[[10], [258]], [[5], [33], [129]], [[18], [20], [24]], [[48]]]⟩
def k11_0 : Cache := ![(recBits% 11 0xda2b436828c516a2b4528750ca0f41a82aac556aa55429752ca554a28e51aa3145a89510a1d43285326648c81582ae558a714d298524a414728a3cc790f11e032c648c815029c5287c0f21e0340670cc1943205e0ba1702d8590b015c2b0550800fc1e0350660c41802e03a0700d81a03204c09010),(recBits% 11 0x1b4968ed0d18a2d45686d0ca1742684507556aa954aa852ca554a28d518a2d4428532864cc9191320560ab1552a8538a694c296528a494828e5147a0f31e2330658c91902a05287c0f61e83c0680ca1902f05d0b816c2d0590b015c2a83e07a0f01b0350680cc190310600bc1681d03604c0880f),(recBits% 11 0xda4b47686d0518a2f4568a50da1942e85509a1141e83505558aa55429852ea554a28c516a294428750ca14ca193324560ab95429a530a51492905147a0f21e2330650c91902a4540a714c2943e07a0ce1942e85b0b21602b8560800f41e0340660c81882f05c0b40e81a03204808810),(recBits% 11 0x1b4968ed0d18a2f45a8ad0da1942e84d08a0f419562ab554aa14c29752ca514728c514a254428750a648c89902b0554aa14e29852ca514928e518a28f11e0330658c91902a0530a50f61e83c0670cc1943205d0b816c2d0580ae1582a83f07c0f41e03606a0d0198320620c01702d03a06c0d01902604808810)]
theorem table11_0 : correct roots z11.1 d11_0 k11_0 = true := by decide +kernel
theorem single11_0 : fast roots z11.1 z11.2 d11_0 k11_0 1 = true := by decide +kernel
def q11_0 := quick z11.1 z11.2 d11_0 k11_0 2
theorem step11_0_0 : (pairRows.take 40).all q11_0 = true := by decide +kernel
theorem step11_0_1 : ((pairRows.drop 40).take 40).all q11_0 = true := by decide +kernel
theorem step11_0_2 : (((pairRows.drop 40).drop 40).take 40).all q11_0 = true := by decide +kernel
theorem step11_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q11_0 = true := by decide +kernel
theorem double11_0 : fast roots z11.1 z11.2 d11_0 k11_0 2 = true := by
  change pairRows.all q11_0 = true
  apply joinRows 40 step11_0_0
  apply joinRows 40 step11_0_1
  apply joinRows 40 step11_0_2
  exact step11_0_3
theorem checked11_0 : check roots z11.1 z11.2 d11_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table11_0 single11_0 double11_0
theorem pass11 : certify roots z11.1 z11.2 d11_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked11_0,Bool.and_self]
  · decide +kernel
theorem ready11 : ready (base roots) (OddTwo.Small.colour z11.1) z11.2 := word lab tri pass11
def batch : Palette := [z8, z9, z10, z11]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready8
  · exact ready9
  · exact ready10
  · exact ready11
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B8

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y1.B12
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

def z12 : ℕ × Shade := ((recBits% 11 0x39029152090304a08c0a80ee09c0a2142682904a0840c810a0940216414618a21422804c89810c1482804908c1142203205009812814), 2)
def d12_0 : Data := ⟨![[(5, 5), (8, 3), (6, 7), (1, 6), (4, 4)], [(7, 0), (4, 6), (5, 1), (2, 7), (0, 3)], [(8, 0), (1, 5), (3, 3), (6, 1), (7, 4)], [(8, 7), (3, 8), (6, 4), (5, 0), (7, 3)]], ![[[80], [258], [40, 258]], [[5], [17], [5, 24]], [[10], [258], [80, 258]], [[40], [40, 80]]]⟩
def k12_0 : Cache := ![(recBits% 11 0xda4b4768a8c516a2943285509a1141e82aac556aa954aa8530a5d4b295528a3945a8a512a2143a86326640ac1572aa550a714b294524a414628a3cc790f119832c648a814e2983d87a0f21e0338660ca1702d85a0b01582a83f07c0f41e0360680cc1903105e0b81681d03806c0d0190260440800f),(recBits% 11 0xda4b47686d0518a2d4528750da1942e85508a0f41a82aac556aa954a9852ca554728c516a2143a86326648c81582ac554a714d29852ca514828e518a28f41e63c0660c91902a0530a50f81ec3d0680cc1902f05d0b81682b8550800f81e83c06c0d4198320600bc1681a03204808810),(recBits% 11 0xda4b4768ad0d18a2f45a8ad0da1942684507a0caad54aa852ea594aa9451aa314528850ea14ca191320560ab15529c530a514928e518a28f41e63c8788f019832c648c815029c530a50f81ec3c8680ce1983205e0ba1702d0590b015c2b05507e0f41e0360640c41802e05a0740d81a03204c09011),(recBits% 11 0x1b4968ad0d18a2f45a8ad0ea1b42e84d08a0eaad552a852ea594a28d518a2d4428750ca14c9991320560aa95429c534a5149290518a28f41e43c0660ca1522985287c0f41e0340670cc1943205e0ba1702d85a0b21602b8560800fc1e03606a0d0190310600bc1681d03806c0d0190260440800f)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x390b20e40a4548640413815021c0a1242282102a042204288490820e30c51099130218428840c01482804a08a0c4158260480580700d), 1)
def d13_0 : Data := ⟨![[(5, 6), (6, 5), (7, 4), (3, 7), (4, 3)], [(5, 0), (7, 5), (8, 2), (3, 3), (6, 4)], [(8, 3), (7, 8), (2, 7), (1, 0), (5, 5)], [(4, 6), (6, 3), (1, 2), (8, 4), (2, 0)]], ![[[40], [20, 40], [40, 80]], [[40], [136], [40, 258]], [[258], [260], [132, 258]], [[18], [80], [80, 258]]]⟩
def k13_0 : Cache := ![(recBits% 11 0xda4b4768ad0d18a2f45a8ad14a1d4368650aa1342283d06a0aab154aa8530a5d4aa8e51aa2d4528850ca14c9992320560ab9562a8538a614a292520a39451e63c8788cc1922a4538a60f41e43c0670cc1902e85b0b41602b8560aa1001f03d0780d81a0330640c41782d03a0700d01902604808810),(recBits% 11 0x6d25a3b434628bd15a2943a86d0aa13422832ac554a614ba96528a3946a8c514a2543a85326648c89572ac554aa14d29852ca514828e518a28f41e63c8788ca1922a4540a714c1f03d0790f01a0338660c81742e05b0b41642c0560aa1001e83c06c0d0198320620bc1681c0360680c8130240440800f),(recBits% 11 0x368ed15a1a3145e8650ba1341e832ac554aa14c297528a394628a512a2143994324644c81582ae554aa14e296528a494828e514798f21e032c650c91902a0530a50f81ec3d0790f019c328640bc1702d85a0b21602b8560aa1001f83d0780d81a0320600bc1702d03a0700d0190260440800f),(recBits% 11 0x3692d15a1b4145a8ad14a1d42e85507a0d41555aaa552aa14ba9652aa3946a8b514a254428750a64cc91572ac550a714d294524a414728a3d0798f21e2330650c91902a4540a714c2943e07b0f41e4338660ca1782d8590b01581f83d0780d81a8330640c41802f05c0b40d81a03204c09010)]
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
def z14 : ℕ × Shade := ((recBits% 11 0x721522a4304e04c0880ae05c022042281ca091021641882904184304600a3134260420520a2120230440640c41802a04a0900700d), 0)
def d14_0 : Data := ⟨![[(8, 7), (3, 5), (0, 4), (4, 8), (7, 6)], [(1, 2), (5, 4), (7, 7), (2, 3), (8, 5)], [(6, 5), (2, 4), (8, 1), (1, 7), (5, 2)], [(5, 6), (3, 2), (7, 5), (6, 4), (4, 3)]], ![[[17], [129], [12, 129]], [[132], [258], [48, 258]], [[68], [48, 68]], [[80]]]⟩
def k14_0 : Cache := ![(recBits% 11 0xda4b4768ad0d18a2d4568750da1942e84d08a0caad552a852ea594aa9451aa3145a8a50ca14ca192322640ac1572ac554aa14e29852ca51492905187a0f21e2330650c81522a0530a50f81e83c0660ca1902f05c0b61682c8550800fc1f03606a0c81883005a0740e01a0320480800f),(recBits% 11 0x6d1da2b4145a8ad14a1942e84507a0cab155aa9550a614aa8e51aa2d44a8850ca14ca193324644ac1562aa550a714d29852ca494828c5147a0f31e0330658ca1902a4540a714a1f03d87a0f21e0340660ca1902f05d0b816c2c0570ac1542003d0780d81a8340620bc1702d03a06c0d01902604808810),(recBits% 11 0x1b47686d0518a2f4528750ba1542283505558aad54aa852ea594a28e518a2d45289510a1d43285326648c89582ae538a614b29251ca30f21e23c0658ca192320540a614a1f03d87a0f21e0340670cc1902f05b0b41642c0570ac1001f03c06c0d0190310600bc1702d03a0700d8190260440800f),(recBits% 11 0x3692d1da2b434628bd16a2b45286d0ca1742a84d08a0f415562ab550a614ba9451ca3545a8a512a2143285324640ac1562aa550a714c296528a494728c514798f21e2330658ca1522a0538a60f61e83c0670cc1942e85c0b61682c0560aa1001f83e0780d81a0320600bc1681d03806c0d01902604808810)]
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
def z15 : ℕ × Shade := ((recBits% 11 0x72052182702a04c0680b011c122144084908a1040e50c84105208304600a3134260430850c41842884a08c1101802a0520a00b00d), 0)
def d15_0 : Data := ⟨![[(6, 5), (1, 8), (5, 1), (2, 3), (7, 6)], [(5, 7), (7, 2), (8, 5), (6, 6), (1, 3)], [(0, 1), (3, 5), (5, 2), (4, 7), (8, 4)], [(8, 3), (2, 6), (7, 5), (3, 4), (6, 7)]], ![[[66], [66, 132], [66, 136]], [[258], [132, 258]], [[17], [257], [40, 257]], [[132], [136]]]⟩
def k15_0 : Cache := ![(recBits% 11 0x3692d1da1b414628b514a1b43285509a1141e83505554aa55429652aa5146a8c514a2143a8532864cc91582ac554a714d29251ca30f41e23c0660cb1902a0530a50f61e83c8780d0198328640bc1742e05a0b21602b8560800f41e03606a0d0190310600bc1702d03a06c0d0190260480880f),(recBits% 11 0x6d25a3b434628bd15a2942e85509a1141955aaa550a614ba9651aa3145289510a1d42994324644c81582ac554aa14c296528a394628a3cc790f119832c650c915229c5307c0f41e43c0680ce1983205d0b816c2d0590b01582a84007e0f81e83c06a0d0198310600bc1702d03a0700d81a0320480880f),(recBits% 11 0x6d1da1b4145e8b515a294368650ba1541e832ac556aa95429852ca554a28e51aa3145a8a512a2143a86328648c89902b055cab1552a8538a694c296524a414728c3d0788f019832c640a91502983e07a0f01a0328640b816c2d0590ae1001f83e06c0d0190310600bc0e01b03404c09010),(recBits% 11 0x1b4968ed15a1a3145e8b50ea1b43284507a0cab154a97528a3946a8b514a254428650a64cc919132055cab15429a530a594a29051ca30f41e63c8788cc194324640a915029c5287c0f41e0340670cc1902f05c0b61682c8580ac1542003e0780d0198320620bc1702d03a06c0c8130240440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y1.B12
