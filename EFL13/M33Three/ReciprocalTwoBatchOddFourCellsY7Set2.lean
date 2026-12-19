module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B32
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z32 : ℕ × Shade := ((recBits% 11 0x3806a0d4094504a0840a81301d893116208851020a410810c012120c41049091116214310600a0124230450660a00c81802c0380680c), 1)
def d32_0 : Data := ⟨![[(0, 3), (7, 4), (2, 2), (5, 7), (4, 8)], [(5, 3), (4, 4), (3, 7), (7, 8), (6, 6)], [(6, 8), (1, 4), (4, 7), (8, 0), (7, 6)], [(3, 6), (8, 7), (5, 5), (2, 0), (6, 4)]], ![[[5], [33], [5, 34]], [[136], [17, 136]], [[66], [258], [17, 66]], [[36], [260], [72, 260]]]⟩
def k32_0 : Cache := ![(recBits% 11 0x3e13c1f80a3145e8ad14a1d4368650ba1542283d06558aad5528e51aa3145289510a1cf21e23c2780b616b2d25a0a714d29852ca514929051ca30b816a2d0560ab1542a45307b0f41e43c0670ca1902e85b0b41602b85607e0f41e03606a0d0198320620c01782e0440840f81d03804c08810),(recBits% 11 0x1f09e0bc0f80a3145e8b515a294368650ba1542683d06a0aab154a8e518a2d4528950ea19429e33c4784b59692d0534a614b294520a394628a2dc5b0b515c2b0558a915029c5307c0f61e0340670cc1902f05d0b81682c0570aa1001e83c06c0d4198320620c01702d0440841001f03a0700d8190260480800f),(recBits% 11 0x7c1781f014628b515a2943285509a0f41955aaa552aa146a8c514a2143a8650a790f19e23c25b0b596a2d2538a614929051ca30b716c2d45a0ae15a2b0548a814e2985287c0f61e43c0680ce1943205e0ba1682c0560aa1001f83e07a0d81a8340640c41782e05a0881082003c0740e01b03204c0900f),(recBits% 11 0xf84f07e0bc0518a2943a86d0ca1342283d05558aad552a951ca3545a8a512a2143a8650a78cf09e02d65a8b494c296528a414628a2e05a8ae15a2ac550a91502985287c0f61e4340660ca1902f05d0b816c2d0590b015c2b04007c0f41b0350680cc1882f05c0881001f03c06c0d0190260480880f)]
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
def z33 : ℕ × Shade := ((recBits% 11 0xe02a85506a04a382504205409808c45882c0414825042064086049110a2104188288a10a210310600a4124190310520a0130250480600a80f), 4)
def d33_0 : Data := ⟨![[(5, 7), (4, 6), (7, 8), (8, 2), (6, 1)], [(7, 6), (8, 0), (3, 2), (4, 8), (5, 5)], [(2, 7), (1, 0), (5, 6), (6, 8), (8, 3)], [(7, 2), (2, 8), (4, 3), (6, 0), (3, 1)]], ![[[96]], [[24], [136], [24, 258]], [[36], [258]], [[136]]]⟩
def k33_0 : Cache := ![(recBits% 11 0xf84f03e028c516a2b4528750ca1541e83505558aad54aa851ca3545a89510a19429e23c25acb51692d0534a614b294520a39451702dc5b0b515c2b4560ab1522a0538a60f81ec3d0780d019c330640bc1702d0590b015c2a84007e0f81e03606a0d0198320620c01782e0420800f81e03a06c0d0190260480800f),(recBits% 11 0x1f09e0fc1517a2d4528750da1942684507a0aab155a8e51aa3145a8850ea18f19e13c05b0b59692d0534a614b294524a414728c2dc5b0b415a2b0558aa15029c530a50f21e0340660ca1902f05b0b41642b8550800fc1e83606a0cc190310600b8168220420800f81e03a0700d0190260440800f),(recBits% 11 0x3e0fc1781f0145e8b515a1b42a84507a0d415562ab554aa14728d518a254428750ca14f21e13c05b0b51692d0538a614a292518a28b816e2b8568aa1502985287c0f61e83c8780d019c330650bc1742e05a0b21602b8550800fc1e8350680c81883005e0b8110210400740e01b03404c0880f),(recBits% 11 0xf84f07e0bc0d18a2f45a8a50ea1b43285d0aa1141e83505554aa54728d518a2d44a8850ea18f21e23c25a8b496829c530a594a29251ca31451702d85a0ae15a2b0558aa1522a0530a50f61e43c0680ce1902f05d0b61642b05507e0f81e0350660c81802f05c0b41082003c0740e01b0260480880f)]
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
def z34 : ℕ × Shade := ((recBits% 11 0x6a1ca294328209410811016023125828810520940c810c012224041882904114220430620c2140248480620c0150270360580a80d), 0)
def d34_0 : Data := ⟨![[(6, 3), (4, 7), (5, 6), (3, 2), (7, 8)], [(8, 2), (1, 7), (5, 3), (6, 6), (4, 5)], [(0, 1), (8, 4), (5, 8), (7, 7), (2, 2)], [(7, 3), (6, 2), (4, 4), (8, 6), (2, 7)]], ![[[24]], [[18], [34]], [[33]], []]⟩
def k34_0 : Cache := ![(recBits% 11 0x1f07e0bc0f80a3145e8b515a2943a86d0ca1742a84d08a0f419552a9550a3545a8a510a1d432853c878cf096c2d45a4a714d29852ca494828e2e05b8b51682b8568ab1542a4540a614a1f03c0680ce1983205e0ba1702c8580ae1542003e07a0d81a0330640bc1702d0420800f81e03a0700d0190260440800f),(recBits% 11 0x1f09e0fc1781a2f45a8ad0ea1b43284d08a0cab155aaa552aa14728c514a2143a8650a790f09e02d45a4b414e298528a494728a2e05b8b51682b4550a91502985287a0f21e0338660ca1902e85a0b015c2b0550800fc1e83c06c0d41a0320620c01782e05a0881082003c0740d81a03204c09011),(recBits% 11 0x1f09e0bc0517a2d4528750da1942684507558aa954a8e518a2d4528950ea18f21e33c25b0b596a2d25a0a714d29852ca514928e5185b8b51682b8568ab1542a45407c0f61e83c8780ce1983285e0ba1702d85a0b21602b85607e0f81e83c06c0d41a0320620c01702103e0780e01b03404808810),(recBits% 11 0x1f09e0bc0d16a2b4528750ca1742a84d07a0cab155aaa552a394628b512a2143a863c878cf11e02d85acb516829c534a614a29051ca28b716c2d45a0ae15a2b0558aa1522a0530a50f81e43c0670ca1902f05d0b61642c0560aa0fc1f03d06c0d4198320620c01782e05a0841001f03c06c0d0190260480880f)]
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
def z35 : ℕ × Shade := ((recBits% 11 0xe01c0150e514a194102203405624b011122041281902a042444848510921041482092122228440850c218029050094124188240320600b80e), 0)
def d35_0 : Data := ⟨![[(6, 5), (2, 7), (4, 2), (3, 4), (5, 8)], [(2, 1), (5, 3), (7, 8), (4, 4), (8, 5)], [(6, 2), (8, 4), (0, 5), (4, 7), (3, 8)], [(8, 2), (1, 8), (6, 1), (5, 4), (7, 6)]], ![[[12], [20], [12, 34]], [[20], [384], [20, 384]], [], [[130], [258], [36, 258]]]⟩
def k35_0 : Cache := ![(recBits% 11 0x7c2783f05e07c0518a2f45a8a50ea1b43285d0aa1342283d06a0aab1552a951ca3545a8a512a2143a853c6788f096c2d45a4a714d298524a414728c2dc5b0b415a2b0558a814c2943e0790f01a03385e0ba16c2d0590b01582a8400780d81a0330640c41782e05a0881082003c0700d8190260440800f),(recBits% 11 0x3e0fc0517a2d45686d0ca1742283d06a0aaad54aa851ca3545a8a512a21432853c878cf11e02d85acb51692d0538a694c296528a494828e5145c0b716c2b4560aa1522a0538a50f81e83c0660ca1782e05b0b41642b8560aa1001f83e07a0d81a8340660c81883005e0b8110210400740e01a0260440800f),(recBits% 11 0x1f09e0fc1780a3145e8b514a1d4368650aa1342282aab552aa14728d518a2d44a8650a790f19e23c25acb516929c530a59492905185c0b716c2d45a0ae15a2ac550a91502983d0790f01a0328640bc1702d85a0b21582a83f07c0f41a8340660c81802e05a0881082003e0780e01a03204c0900f),(recBits% 11 0xf83f05e068c517a2d4568750da1141e832ab554aa55428d518a2143a8650a790f09e02d65a4b414e29a528a494828c5145b0b51682b8560aa15229c5307c0f61e83c8780d019c330650c81742e05a0b21602b8560aa1001f83e07a0d81a8340640c41802e05a0881082003c0740e01b03204c0880f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B32

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B36
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z36 : ℕ × Shade := ((recBits% 11 0x350a514a082504604c0880d01602313584b0560221414810c090a21242082904122240440860c21802884608a0c01502904e0680c00d), 0)
def d36_0 : Data := ⟨![[(5, 6), (7, 5), (4, 8), (2, 4), (3, 7)], [(6, 5), (1, 8), (7, 6), (8, 2), (4, 1)], [(4, 5), (8, 1), (2, 7), (6, 6), (5, 8)], [(6, 1), (3, 4), (8, 8), (0, 5), (7, 3)]], ![[], [], [[260]], [[9], [65], [129]]]⟩
def k36_0 : Cache := ![(recBits% 11 0x3e13c1f82f014628b515a1d4368650ba1542283d06a0aaad552a851ca3145289510a1d429e43c6788f096b2d45a4b414d29852ca514929051ca31451702d85a8ae15a2b0558a914e2983d8790f01a0328640bc1742d85a0b21602b03e07a0f01a8340660c01702d0440800f01d0360680c8130240440800f),(recBits% 11 0x1f09e07c0518a2b4528750ca1542683d06a0aab154aa851ca354528850ca14f21e23c25b0b596a2d2538a694c292520a39461702dc5b0b51682b4560aa1522a0538a614a1ec3d0790f0198328640ba1702d0580ac1541f83e07a0f01b0350640c41802f05a0881082003a0700d81a03204c0880f),(recBits% 11 0x1f09e0fc1780a314528750da1942a84d08a0aab155aaa552aa14728d518a2d45289510a1d429e23c2780b616a2d25a0a714b294524a394628a2dc5a8b415a2b0550a814e2985287c0f61e83c8680ce1942f05d0b816c2c8570ac1001f83c06c0d0198320600bc1702d0440840f81d0380680c8130240440800f),(recBits% 11 0x3e0fc0f80a3145e8ad14a1b42e85509a0d41555aaa550a354628a50ea18f21e33c4784b616b2d4538a694c29651ca30b716c2d45a0ae15a2b0558a914e2943d87a0f01a0338660ca1902f05d0b816c2d0590ae1582a84007e0f81b0350680c81882d0440800f81e03a06c0d0190260440800f)]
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
def z37 : ℕ × Shade := ((recBits% 11 0xd4194104a0540880ec49882c158088910a0a40c8150218230248490106126224430840c4148288500961182282a0520a01281a0320540a00c), 4)
def d37_0 : Data := ⟨![[(7, 8), (4, 1), (5, 0), (6, 7), (1, 3)], [(8, 6), (7, 2), (4, 5), (3, 8), (2, 1)], [(4, 0), (3, 5), (7, 1), (6, 8), (8, 7)], [(6, 1), (0, 0), (8, 3), (5, 7), (2, 2)]], ![[[18], [66], [18, 96]], [[136], [20, 136]], [[384], [72, 384]], [[5], [5, 96]]]⟩
def k37_0 : Cache := ![(recBits% 11 0x1f09e0fc0d18a2f45a8ad14a1b43285d0aa1342283d06558aad552a951aa3145a8950ea18f21e13c05a8b4968296528a494728c5145c0b716a2b4558aa1522a0530a50f81ec3d0780d01983205d0b81642c0570aa1001f83d0780d0198320620c01782e05a0841001f03c0700d81a0320480880f),(recBits% 11 0x1f09e0fc1517a2d4568750da1742683d06558aa94728d518a2944a8850ea14f21e33c4784b616a2d25a0a714d29852ca514929051ca314516c2d45a0ae15a2b0550a91502985287c0f21e0338650c81782d85a0b21602b03e07a0f01b0340660c81882f05a0841001f03806c0d0190240440800f),(recBits% 11 0x7c1f81a2f45a8ad14a1b43285507a0d415562ab550a3946a8b514a21432853c8788f09e02d85a8b414e29852ca494728c5145c0b616a2d0570ad1582ac550a915029c5287c0f61e8338660ca1782e05b0b21602b8560800fc1f0350680c81883005e0b41102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x3e13c1f80a2f4568a50ea1b42e85509a11415562ab554aa55428e51aa3145a8a512a1d429e43c4784b616b2d2538a694c292520a38b616a2d0560ab1542a4538a50f81ec3d0790f0198328640bc1742e05b0b41642c0570aa0fc1f03c06c0d0198320600bc1682104007c0f01c03204c09011)]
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
def z38 : ℕ × Shade := ((recBits% 11 0x380aa0d4094528650411815022022c044488104a0640a6049010a21241882904126228310520a012c2283206209c0d0190300580680c), 2)
def d38_0 : Data := ⟨![[(7, 3), (8, 0), (2, 1), (5, 5), (6, 8)], [(6, 5), (4, 7), (1, 1), (5, 6), (3, 3)], [(2, 3), (6, 4), (4, 6), (8, 8), (7, 7)], [(8, 6), (5, 3), (4, 0), (7, 8), (0, 5)]], ![[[36], [36, 384]], [[66], [72], [24, 66]], [[384], [12, 384], [20, 384]], [[33], [129], [33, 384]]]⟩
def k38_0 : Cache := ![(recBits% 11 0x3e13c1f82a3145e8a50ea1942a84d08a0aab1552a951ca354628b512a2143a863c4784f016b2d25a0a694c296528a414728c5145a8b415c2b0558aa15229c5287c0f61e83c8780d01943205d0b816c2d0590b015c2b0550800fc1e83c06c0d41a0320600bc1702d0440840f81e03a0700d01902604808810),(recBits% 11 0x3e13c1f82f03e028c517a2d4568a50ea1b42e84d08a0d41555aaa552a3946a8b514a2543a8650a790f11e12d65a4a714b292520a38b816c2d45a0ae1562a8548a714c2943d87a0f01a0338660bc1742d0590b015c2a83e07a0f01a8330640c01782e05a0881081e03a0700d81a0320480800f),(recBits% 11 0xf82f014628b515a1d43285d0aa1341e83505556aa954aa851aa3145a8a510a19429e43c6788f016c2d65a8b414e29a528a414728a2e05b0b515c2b4560aa1522a0538a614a1f03d8780d019c3285e0b61682c8580ac1542003f07a0d81a8340660c81882f05c0b41082003e0740e01b02604808810),(recBits% 11 0x1f09e0bc0d18a2f45a8ad0da1942e84507a0caa954aa851ca3145a8a50ea18f21e33c4780b616b2d45a4b414e29a530a594828e518a28b816c2d0570ad1582a8540a50f81ec3c8780ce1943205e0b61682c0560aa1001f83e07a0d81a8330640bc1702d0440841001f03c0700d81a0320480880f)]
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
def z39 : ℕ × Shade := ((recBits% 11 0x7016009452865041281301602311620b051020a41281cc192221442083105120228430840c61482804a092120220320620a4140250360580a814), 5)
def d39_0 : Data := ⟨![[(6, 7), (5, 6), (7, 0), (8, 1), (4, 4)], [(1, 1), (6, 2), (2, 0), (7, 4), (8, 6)], [(2, 2), (4, 3), (0, 4), (5, 0), (8, 8)], [(3, 0), (6, 1), (4, 6), (5, 3), (7, 7)]], ![[], [[130], [258], [260]], [[257], [260], [36, 257]], [[136]]]⟩
def k39_0 : Cache := ![(recBits% 11 0x1f09e07c0516a2b4528750ca1742a84d07a0d415562a9550a3946a8a512a21432853c878cf116b2d45a4a714d29852ca494828e2e05b0b415a2b0550a915029c5287b0f41e43c0670cc1943205d0b816c2b8560aa1001f83e0780d81a8340660c81883005e0b8168220420800f81e03a0700d81a0260480800f),(recBits% 11 0x7c1781f014568a50da1942283d06a0aab1552a9518a2d44a8750ca14f21e33c4780b616a2d0538a694c29051ca28b816e2d4570ac1562a4540a714c2943e07b0f41e43c0680ce1943205e0ba1702d8590b015c2b03f07a0f01b0350680cc1883005e0b41102103e0740e01a03204c09010),(recBits% 11 0x7c1f82f03e028bd15a1b43285d08a0aab155aaa552aa14728d518a2d4528850ca14f11e13c05b0b59692d0538a694c296528a494828c5145c0b616a2b8558aa1522985287b0f41e0340670cc1782e85c0b41642c0550800fc1f03d06c0d41a0320620c01702104007c0e81c03404c0800f),(recBits% 11 0x3e0fc1781f014628bd16a2b4528750da1942e85509a0f41a82aab554a3545a8a510a1d432853c8788f016c2d65a8a714d298528a494828a2e05b0b415c2b0558aa15229c530a50f81ec3c8680ce1943205d0b61682c8580aa1001f83d06c0d0198310600bc170220420800f81e03806c0d01902604808810)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B36

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B40
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z40 : ℕ × Shade := ((recBits% 11 0x700e00a8328a50c1281502203405808b0960ac044082d032053026009110a2124104808910e18c290500901181883004c0900d0190300540680c), 1)
def d40_0 : Data := ⟨![[(6, 8), (3, 7), (5, 0), (1, 4), (7, 5)], [(4, 0), (7, 4), (2, 6), (5, 5), (3, 2)], [(2, 8), (8, 0), (4, 6), (5, 4), (6, 7)], [(4, 3), (8, 8), (7, 2), (0, 0), (6, 5)]], ![[[10], [72], [130]], [[20], [20, 72]], [[260], [66, 260]], [[384], [9, 384]]]⟩
def k40_0 : Cache := ![(recBits% 11 0x7c1f82f03e028c516a2b4528650ba1542684507a0aaad552a8518a2d4428750ca14f21e33c25b0b514e29852ca494828e5185c0b716a2d0570ab1542a4540a60f81ec3d0670cc1943205e0b816c2d0590ae1582a84007e0f81e0360640c01782d0440800f01d03806c0d0190260440800f),(recBits% 11 0xf84f07e0bc0518a2f4528750ca1742a84d08a0f41a82aab554aa14728d518a2944a8850a790f11e13c05acb516829c534a594a292520a394628a2e05a8b41582ac550a914e2985287b0f41e4340650bc1742e05b0b21602b83f07a0f01a8340660bc1702d0440840f81e0380680c8130240440800f),(recBits% 11 0x3e13c1f82f014628b50ea1b43285508a0f415562ab554aa55428e51aa3145a89510a19429e23c2780b51692d0534a594a29051ca31451702d85a8ae1582ac550a914e2983e07b0f21a0338650bc1742d85a0b21582a84007e0f81e83606a0d0190310600bc1702d0420800f81d03806c0d0130240440800f),(recBits% 11 0x3e13c1d18a2f45a8a50da1942a84d07a0aab155aa9550a3946a8a512a19429e33c4784b596a2d25a0a694c296528a394628a2e05b8b616a2d0570ad1562a8548a714a1f03d87a0ce1983285e0ba1702d8590ae1582003f07c0f41b0340660c81782e05a0881082003e0780e81a03204c08810)]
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
def z41 : ℕ × Shade := ((recBits% 11 0x350aa0ca29432820941081301188b105868850520840c814c118024442c82892122220430620c0144250300540a41282402e0380680c), 6)
def d41_0 : Data := ⟨![[(2, 4), (7, 7), (6, 0), (3, 8), (5, 3)], [(0, 5), (2, 7), (7, 1), (4, 3), (5, 0)], [(8, 3), (4, 1), (5, 2), (7, 4), (6, 7)], [(3, 0), (8, 8), (6, 1), (4, 7), (1, 3)]], ![[[72]], [[17], [12, 17]], [], [[66], [17, 66], [24, 66]]]⟩
def k41_0 : Cache := ![(recBits% 11 0x7c2783f014628bd16a2b43a86d0ca1742a84d08a0f41a82aac554aa14728d518a2944a8850ea14f19e13c05b0b494e296528a494828c5145b8b616a2b4560ab1542a0538a60f81e83c8780d019c330650bc1742e05b0b21602b0550800f81e8360680cc1902f05c0b41102103e0740d81a0260480880f),(recBits% 11 0x7c1f81f014628bd16a1d4368650ba1542684506558aad54aa851ca3545a89510a18f19e23c25b0b596a2d25a0a714d29852ca514929051ca30b716c2d0568ab1542a0538a60f81e83c8680cc1902f05c0b61682b8560800fc1e03606a0d0198320620bc170210400780e81c03604c09011),(recBits% 11 0x1f09e0bc0d18a2f45a8ad0ea1b42e84d08a0eab154aa851ca3145a8a512a1d432853c6784f016a2d25a0a694c296528a414628a2e05b8b51682b8568aa1522985287c0f61e83c0680ce1902f05c0b41642c0570aa1001f83e0780d81a8340660c81883005e0b81102104007c0f01d03806c0d0190240440800f),(recBits% 11 0x1f09e0fc1518a2f45a8a50da1942a84d08a0aab155aaa552a354628b514a254428750ca14f21e33c2780b616b2d2534a5149290518a28b816e2d85a8b415a2ac550a915029c530a50f81e83c8680cc1943205c0b61682c8570ac1001f83d06a0d01983005e0b81082003e0740e01b0320440800f)]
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
def z42 : ℕ × Shade := ((recBits% 11 0x700d41a8128a0941182102e022c34448851020a41281902180246428831051222284408610a210300520a01282484808a0c81882904a0900c016), 1)
def d42_0 : Data := ⟨![[(8, 0), (6, 7), (5, 6), (3, 5), (2, 3)], [(8, 6), (3, 0), (5, 3), (6, 5), (4, 4)], [(7, 3), (6, 2), (4, 0), (8, 5), (2, 8)], [(5, 0), (7, 4), (0, 8), (4, 6), (1, 3)]], ![[[12], [260], [34, 260]], [], [[20], [384], [20, 384]], [[3], [130], [33, 130]]]⟩
def k42_0 : Cache := ![(recBits% 11 0x1f09e0fc1781a2f45a8750da1942e84d08a0f419562aa550a3946a8b514a2543a8650a790f19e02d85a8b414e29a530a51492905145b8b51682b8558aa1522a05287c0f41e43c0660ca1902f05d0b81682c8580ae1582a83d0780d81a0330640bc1702d0420800f81e03806c0d01902604808810),(recBits% 11 0x1f09e0fc1781a3145e8b515a1d4368650ba1342283d06558aad552a851ca354628b512a1d432853c8784f016c2d45a0a614b294524a39461702dc5a8b415c2ac550a91502985287b0f41e0330650c81742e05b0b41602b8560aa1001f83e06c0d41a0320620c0168220420800f81e03806c0d0190260480880f),(recBits% 11 0x3e13c1516a2b4528650ba1542683d06a0aab155aaa552a3946a8c516a2543a863c878cf11e02d65a8b414e29a530a514929051ca28b716c2d0570ac1562a8548a814e2985287c0f61e43c0650c81782e85b0b41642c05507e0f81e83c06c0d41a0320620c01782e0420800f81e03806c0d0190260480800f),(recBits% 11 0x3e13c1f82f014628bd16a2b45286d0ba1542684506a0aab155aaa550a3145289510a14f21e33c4784b616b2d25a0a694c294524a31451702dc5b0b515a2b0558a91502983e07a0f21e0340660ca1902e05b0b41642b0550800f81e83c06a0d0198320600b81682104007c0f01d03806409010)]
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
def z43 : ℕ × Shade := ((recBits% 11 0x3806a15409432820940a8130220340558088910a0a41081cc11812444849010b20a4104909010c214420610a41442804a0921181982a0320600a00d), 6)
def d43_0 : Data := ⟨![[(4, 8), (1, 1), (7, 7), (5, 2), (6, 4)], [(7, 3), (4, 0), (2, 2), (8, 1), (5, 8)], [(8, 8), (7, 4), (4, 3), (3, 5), (6, 1)], [(8, 0), (5, 4), (3, 1), (0, 5), (6, 2)]], ![[[66], [33, 66], [66, 384]], [[384], [34, 384]], [], [[9]]]⟩
def k43_0 : Cache := ![(recBits% 11 0x7c2781f0145e8b515a2943a86d0aa1342283d06a0aab155aa9550a3946a8a512a21431e23c2780b59692d0534a614828e518a28b816c2d45a0ae1582a8548a614a1f03d0790d019c3285e0ba1702c0570ac1001f83e07a0d41a0320620c01782e05a0881082003c0740e01b03204c0880f),(recBits% 11 0x3e13c0d18a2b4528750ca1742a84d07a0d415562ab554aa54728d518a2d4428750c78cf11e13c05b0b596a2d25a0a694c296528a494828e5185b8b51682b4560aa15029c530a50f81ec3c0680ce1902f05d0b81682c8580ae1541f83d0780d81a8340660c81883005e0b41102103e0740d0190260480800f),(recBits% 11 0x3e13c1f82a3145e8b50ea1b43285d09a1141e832ac554aa14728c514a25442873c6788f09e02d45a4b414d29852ca414628a2e05b0b51682b8568ac1562a8548a814e2985287c0f21e0340670ca1902f05d0b61682c8580aa1001f03d06c0d01903105e0b81682204207c0f01c0360680c8130240440800f),(recBits% 11 0x3e0fc1781a3145e8b50ea1b43285d09a0f419562ab552aa14728c516a2944a8750ca14f19e23c05acb496829a530a594a28e518a28b816c2d0570ad1582a4538a50f61e43c0680ce198328640bc1742e05b0b41642b8550800fc1e83c06c0d41903105c0881082003e0780e81a0320440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B40

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B44
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z44 : ℕ × Shade := ((recBits% 11 0x70054394504a08c0a81101560ac044282d032043004889090a20a4104888a112218428840c418430050092118228320600a4140240340640c016), 1)
def d44_0 : Data := ⟨![[(4, 5), (8, 7), (3, 8), (6, 2), (5, 0)], [(5, 5), (2, 8), (7, 7), (8, 3), (3, 0)], [(6, 5), (8, 0), (7, 6), (0, 8), (4, 4)], [(7, 4), (6, 7), (4, 0), (5, 8), (2, 3)]], ![[[24], [24, 36]], [[12]], [[17], [129], [17, 258]], []]⟩
def k44_0 : Cache := ![(recBits% 11 0x7c2783f05e028c517a2d4528750da1942683d05558aa55428e51aa2d45289510a1d431e23c2780b61692d0538a614b294524a394628a2d85a8b415a2b0558aa15029c5287c0f61a0338660ca1782e05b0b21602b8560800fc1e83606a0cc190310600b8168220420800f01d03806c0d0190240440800f),(recBits% 11 0x7c2781f014628b514a1d43285d09a0f41a82aab552aa14728d514a25442863c878cf11e12d65a8b496829c534a614b294524a394628a2e05b8b615c2b4560ab1522a05307b0f21e0340670cc1902f05d0b816c2d0590b015c2b05507e0f81a0330640c01782e05a0881081e03a0700d8190240440800f),(recBits% 11 0xf84f07e028c517a2943a86d0ca1341e82aac556aa55428e516a2944a863c878cf11e12d85acb494d29852ca494728c2e05b8b616a2d0570ad1562a8548a714c2943d87a0f21e0338660ca1902e85c0b61682b0550800fc1f03d06c0d41a0330640c41782e05a0881082003e0780d81a03204c0880f),(recBits% 11 0xf84f07e0bc0d17a2d4568a50ea1b43285d0aa1342283d06a0aab155aaa552a394628b512a2143a863c8788f016c2d65a8b414e29a530a414728a2d85a8b415c2b0558aa15229c5287c0f61e0338650c81782e85b0b41642c0560aa0fc1f03d0780d41a0330640c41802f05c0b41082003c0700d81a0260480800f)]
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
def z45 : ℕ × Shade := ((recBits% 11 0x701600a8528a50c13808b0d10a2041281902a043024889092021442083892122240448880c01482804a092120228310540981201802a0500700d), 2)
def d45_0 : Data := ⟨![[(5, 4), (7, 6), (8, 3), (1, 8), (6, 1)], [(5, 5), (0, 4), (3, 0), (6, 3), (4, 6)], [(4, 0), (5, 1), (7, 4), (2, 6), (3, 8)], [(2, 4), (8, 7), (4, 3), (7, 1), (6, 6)]], ![[[34]], [[9], [33]], [[24]], []]⟩
def k45_0 : Cache := ![(recBits% 11 0x7c2783f014628ad14a1d42e85508a0d415562ab550a394628a512a2143a853c6788f096b2d45a4b414c296528a394628a2e05b8b616a2b8558a915029c5307b0f41e43c0680ce198328640bc1702d85a0b21602b8560aa1001f83e07a0f01b0340660c41802f05c0b41001f03c0740e01a03204c0880f),(recBits% 11 0x3e13c1f82f034628bd16a2b4528750da1742a84d08a0f415562a9550a3946a8c516a2944a8850ea14f21e23c25b0b496829c530a594928e5145c0b716c2d4570ac1562a45407b0f21e0338660ca1742e05b0b41602b8550800fc1e83c06c0d4190310600881082003e0780e81b0320480880f),(recBits% 11 0x3e13c1f81f0145a8ad14a1d4368650ba1342283d05556aa55428e51aa2d45289510a19429e43c6788f016b2d45a4b414e29a530a594a29051ca31451702d85a0ae15a2b0550a915029c3d87a0d01983285e0ba1702d8590b015c2b03e07a0f01a8330640c01782e05a0881001e03a06c0d0190260440800f),(recBits% 11 0x7c2782f014628bd16a1d4368650aa1341e82aac552aa14728c516a2944a8750a78cf11e13c05acb516829a530a594a29051ca31451702dc5b0ae15a2ac550a915029c530a50f81e43c0680ce1942f05d0b41642c0560aa1001f83e07a0d81a8340660c41802f05c0b41102003e0740e01a0240440800f)]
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
def z46 : ℕ × Shade := ((recBits% 11 0xe02c0328a09410817015882c158082904a0840c810c192121242083105208244450880c41802984908c114190310600a8148270340540a00c), 2)
def d46_0 : Data := ⟨![[(3, 3), (4, 7), (0, 4), (5, 1), (6, 6)], [(5, 6), (8, 3), (3, 1), (4, 4), (7, 8)], [(8, 1), (2, 0), (5, 7), (6, 5), (7, 4)], [(6, 4), (4, 1), (8, 7), (2, 6), (1, 0)]], ![[[17], [65]], [[384], [24, 384]], [[260], [130, 260]], [[6]]]⟩
def k46_0 : Cache := ![(recBits% 11 0x1f07e0bc0f80a3145e8b515a2943a86d0ca1742a84d08a0d415562ab554aa54728d518a2944a8850ca14f11e13c05acb516929a530a594828a2e05b0b51682b8560ab1542a4530a50f81ec3d0680ce1983205e0ba1702d0580aa1001f83e06a0d0198310600b81102103e0780e81c03404c0800f),(recBits% 11 0x3e0fc1518a2f45a8a50da1942a84d08a0f41555aa9550a354628b514a2143a8650a78cf11e12d85acb496829c534a614a292520a394628a2e05b8b616a2b8568ac1562a4540a714c1f03c8780cc1943205e0b816c2d0590ae1582003f07a0f01b0350660c01702d0440800f81e03a0700d8190260480800f),(recBits% 11 0x3e0fc1781a3145a8750da1942e84d08a0f41955aaa550a3545a8a50ea19429e43c2780b616a2d25a0a714c296528a494628a2e05b8b415c2ac550a91502943e07a0f21e0340670cc1902f05d0b816c2d0590b015c2b0550800fc1e03606a0d0198320620c01782e05a0841001e03a0700d81902604808810),(recBits% 11 0x1f09e07c0518a2b45286d0ba1542684506a0aaad552a9550a3545a8a512a2143a8650a790f19e23c25b0b596a2d2534a614b292520a30b816c2d45a0ad1582ac550a814e2985287c0f61e83c0680cc1902e85c0b41642b8550800f41e0340660c81883005e0b81682003e0740d81a0320480880f)]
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
def z47 : ℕ × Shade := ((recBits% 11 0x350aa0ca28250420540981101d89311620b0110a0b40c814909202124104909111422042851092120230440660a0130250480540a00e), 0)
def d47_0 : Data := ⟨![[(2, 1), (6, 4), (7, 5), (4, 8), (5, 7)], [(3, 5), (8, 1), (7, 3), (5, 8), (2, 4)], [(4, 7), (1, 6), (8, 3), (7, 4), (6, 8)], [(5, 3), (4, 4), (6, 5), (8, 2), (3, 6)]], ![[], [[12], [260], [130, 260]], [[18], [130], [258]], [[72], [20, 72]]]⟩
def k47_0 : Cache := ![(recBits% 11 0x3e13c1f81f014628bd15a1b43285d0aa1341e83505558aad54aa851ca2d45289510a19429e33c4780b616b2d45a0a714d298528a494828e2dc5b0b515a2ac550a814e2985287c0f41e43c0680cc1942f05c0b61682c8560aa1001f03d06c0d41a0330600bc1702d0440841001f03a0700d81a0260480880f),(recBits% 11 0x1f09e0fc0517a2d43a86d0ca1542683d05558aad54a8e516a2944a8850ca14f21e23c2780b616b2d2538a694c296528a494828e5145b0b51682b8560ab15229c530a50f81ec3d0790ce198328640bc1742d85a0b21602b85607c0f41b0350680c41802f05c0841001f03c0700d0190240440800f),(recBits% 11 0xf84f03e028c517a2b4528750da1141a82aac554aa55428c514a2543a853c6788f09e02d65a4b414d298528a414728c5145c0b716c2d0570ad1582a8548a814e2985287c0f61e83c8680ce1983285e0ba1642c0570ac0fc1f03d0780d81a8340640c41802f05c0881082003c0740e01a03204c0880f),(recBits% 11 0xf84f05e07c0518a2b4528750ca1742a84d07a0d415552a9550a3946a8c516a294428750ca14f21e33c25acb494e296528a494828c5145b8b616a2b8568ab15229c5307b0f41e0340660c81782e85c0b21602a83f07c0f41e0350680cc1903005e0b8168220420800f81e03a0700d81a0260480880f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B44
