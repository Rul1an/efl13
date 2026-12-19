module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y2.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [14, 176, 196, 296, 336]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z12 : ℕ × Shade := ((recBits% 11 0x1c0550aa04a19410460440680b01189311620b0111a0a412814911212144104909011221c308530941242402602c0540680c), 4)
def d12 : Data := ⟨![[(3, 7), (4, 3), (6, 8), (7, 5), (8, 6)], [(0, 5), (4, 6), (6, 2), (7, 3), (8, 8)], [(2, 1), (3, 5), (5, 7), (6, 3), (8, 0)], [(1, 5), (2, 3), (3, 1), (5, 6), (7, 0)]], ![[[72], [136]], [[129], [20, 129]], [[36], [96]], [[36], [130], [36, 136]]]⟩
def k12 : Cache := ![(recBits% 11 0x3e0bc0f80a2f45a8ad14a1b43285d0aa1141e832ac552a3145a8a512a1d432853c878cf09e02d65a4a714d296528a494828c5145c0b616a2d0570ad1582ac550a91502985287c0f61e8340670c81782e85c0b21602b8550620c01782e03806c0d0190260480880f),(recBits% 11 0xf82f03e028bd15a294368650ba1542283d06554aa55428e518a2944a863c878cf09e02d85acb414e29a52ca51492905185c0b716c2d4570ad1562a8540a714c1f03d8780ce1983205e0ba1702d0590b015c1883005e0b80e81c03604c08810),(recBits% 11 0xf83f05e07c0517a2d45686d0ca1742283505558aad552a851ca354628b514a254428750ca14f09e02d85a8b414e29852ca514928e5185c0b715c2b4558aa1522a0530a50f81ec3d0780d019c330650bc1742d85a0b015c2b0550620c01782d03a0700d81a0260440800f),(recBits% 11 0x7c1f82f03e028c517a2d4528750da1742684507a0d41555aa9550a3145a8850ea19429e23c2780b61692d0538a694c296524a414628a2e05b0ae1582ac548a714c2943e07b0f21e0340670cc1902f05d0b816c2c0570ac1541883005c0b40e81b03204c09011)]
theorem table12 : correct roots z12.1 d12 k12 = true := by decide +kernel
theorem single12 : fast roots z12.1 z12.2 d12 k12 1 = true := by decide +kernel
def q12 := quick z12.1 z12.2 d12 k12 2
theorem step12_0 : (pairRows.take 40).all q12 = true := by decide +kernel
theorem step12_1 : ((pairRows.drop 40).take 40).all q12 = true := by decide +kernel
theorem step12_2 : ((pairRows.drop 40).drop 40).all q12 = true := by decide +kernel
theorem double12 : fast roots z12.1 z12.2 d12 k12 2 = true := by
  change pairRows.all q12 = true
  apply joinRows 40 step12_0
  apply joinRows 40 step12_1
  exact step12_2

theorem tray12 : OddFour.Cells.check roots z12.1 z12.2 d12 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table12 single12 double12
theorem pass12 : certifyFull roots z12.1 z12.2 d12 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray12,by decide +kernel⟩
theorem ready12 : readyFull (base roots) (OddTwo.Small.colour z12.1) z12.2 := wordFull lab tri pass12
def z13 : ℕ × Shade := ((recBits% 11 0x380b005419452865041081701602312582b0110a042424808510820c414820931102183004a08c1141d03904e0580a00d), 1)
def d13 : Data := ⟨![[(0, 0), (1, 3), (2, 7), (5, 2), (8, 6)], [(1, 7), (3, 5), (4, 8), (5, 6), (8, 0)], [(2, 3), (3, 0), (6, 8), (7, 6), (8, 4)], [(2, 2), (3, 4), (4, 5), (6, 6), (7, 7)]], ![[[3], [257], [36, 257]], [[258]], [[72], [72, 384]], [[136], [17, 136], [66, 136]]]⟩
def k13 : Cache := ![(recBits% 11 0x7c1f82f03e028bd15a294368650aa1141d562aa552aa14728d518a254428750c790f11e12d85acb516829c534a614a292520a30b816a2d0570ac1542a4538a60f81ec3d0790f01a0338650bc1742e05a0b015c2b0310600bc1701d03806809811),(recBits% 11 0x1f07e0bc0517a2d4568a50da1742283d06a0aab155aaa550a354628b512a2143a8650a788f09e02d85acb516829c534a614929051ca30b816a2d0570ac1562a4538a614a1f03d8780ce1943205e0ba16c2c8560aa0c41802d03a0700d81902604808810),(recBits% 11 0x7c1781f0145e8b515a1b42e85508a0f419562aa550a394628a512a1d432853c878cf016c2d6538a694b294524a414628a2e05b8b515c2b4560ab1542a0538a614a1f03d87a0f01a0338660ba1702d85a0b215c2b0550620c01681d03806c0d0130240440800f),(recBits% 11 0x1f07e07c0518a2f45a8ad0ea1b43285d0aa1342283d06a0aaad5528d518a2d4528850ea19429e43c4784f016c2d45a0a714b29451ca31451702dc5b0b515c2b4560ab1542a4540a714a1f03d8780d019c3285e0ba1682c8560aa0c41802f05a0740e01a02604808810)]
theorem table13 : correct roots z13.1 d13 k13 = true := by decide +kernel
theorem single13 : fast roots z13.1 z13.2 d13 k13 1 = true := by decide +kernel
def q13 := quick z13.1 z13.2 d13 k13 2
theorem step13_0 : (pairRows.take 40).all q13 = true := by decide +kernel
theorem step13_1 : ((pairRows.drop 40).take 40).all q13 = true := by decide +kernel
theorem step13_2 : ((pairRows.drop 40).drop 40).all q13 = true := by decide +kernel
theorem double13 : fast roots z13.1 z13.2 d13 k13 2 = true := by
  change pairRows.all q13 = true
  apply joinRows 40 step13_0
  apply joinRows 40 step13_1
  exact step13_2

theorem tray13 : OddFour.Cells.check roots z13.1 z13.2 d13 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table13 single13 double13
theorem pass13 : certifyFull roots z13.1 z13.2 d13 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray13,by decide +kernel⟩
theorem ready13 : readyFull (base roots) (OddTwo.Small.colour z13.1) z13.2 := wordFull lab tri pass13
def z14 : ℕ × Shade := ((recBits% 11 0x701600a8550651c1181302203405808c45882c24448851020a41281cc118021441449091108184290510a012c228440700980700c), 2)
def d14 : Data := ⟨![[(2, 5), (3, 3), (5, 7), (7, 1), (8, 4)], [(2, 4), (3, 6), (4, 1), (6, 8), (8, 0)], [(0, 6), (1, 7), (2, 8), (3, 5), (6, 1)], [(4, 5), (5, 3), (6, 7), (7, 0), (8, 1)]], ![[[136], [384]], [[72], [20, 72]], [[3]], [[96], [384]]]⟩
def k14 : Cache := ![(recBits% 11 0x7c1781a2f45a8ad0da1942a84506a0aab15428e518a2d4528950ea19429e43c6784b616b2d45a0a694c296528a494828e518a28b816e2d4570ad1562a8548a614a1f03d87a0f01a0338650bc1742e05b0b41642c0570aa0c01782d03a0700d81a02604808810),(recBits% 11 0x3e0fc1781f0145e8b515a1b43285d0aa1141e83505558aad552a851ca354628a512a1d432853c8788f09e02d45a0a714c296524a394628a2e05b8b615a2b0558aa1522a0530a50f81ec3c0680ce1942f05b0b41642c0560aa0c41802f03806c0d0130240440800f),(recBits% 11 0x1f09e0bc0f80a3145e8ad14a1d4368650aa1342283aac554aa14728d518a25442863c4784f016a2d25a0a694c294520a39461702dc5a8ae15a2b0550a814e2983e07a0f21e0340670c81782e85a0b21602b8560620bc1701d03806809811),(recBits% 11 0xf82f0345e8b515a294368650aa1141a82aac552aa14728c516a2944a8750ca14f21e32d85a4b414e29a52ca5149290518a28b816e2d85a0ae1582a8540a714a1f03d87a0f21a0338650bc1742e05b0b21602b8310600bc1702d03a06c0d01902604808810)]
theorem table14 : correct roots z14.1 d14 k14 = true := by decide +kernel
theorem single14 : fast roots z14.1 z14.2 d14 k14 1 = true := by decide +kernel
def q14 := quick z14.1 z14.2 d14 k14 2
theorem step14_0 : (pairRows.take 40).all q14 = true := by decide +kernel
theorem step14_1 : ((pairRows.drop 40).take 40).all q14 = true := by decide +kernel
theorem step14_2 : ((pairRows.drop 40).drop 40).all q14 = true := by decide +kernel
theorem double14 : fast roots z14.1 z14.2 d14 k14 2 = true := by
  change pairRows.all q14 = true
  apply joinRows 40 step14_0
  apply joinRows 40 step14_1
  exact step14_2

theorem tray14 : OddFour.Cells.check roots z14.1 z14.2 d14 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table14 single14 double14
theorem pass14 : certifyFull roots z14.1 z14.2 d14 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray14,by decide +kernel⟩
theorem ready14 : readyFull (base roots) (OddTwo.Small.colour z14.1) z14.2 := wordFull lab tri pass14
def z15 : ℕ × Shade := ((recBits% 11 0x380b005438210260440680b011892c1580881052093004889092020c41449091114214310610a41442804a0901101c8260480540a00f), 2)
def d15 : Data := ⟨![[(1, 1), (2, 0), (3, 8), (4, 4), (5, 5)], [(0, 4), (2, 5), (3, 3), (5, 7), (7, 8)], [(4, 0), (5, 8), (6, 3), (7, 7), (8, 4)], [(1, 7), (2, 8), (3, 4), (6, 5), (8, 6)]], ![[[18], [34]], [[5], [9]], [], [[72], [36, 72], [72, 260]]]⟩
def k15 : Cache := ![(recBits% 11 0x1f07e0bc0f80a3145e8b50ea1b43285d09a1141e83505558aad54a8e51aa3145a89510a1d429e33c4784b616b2d25a0a714d298524a414728c5145b8b61682b0558a814e2985287c0f21e0340660c81702d8590ae1581802e05a0740e01b03204c09010),(recBits% 11 0x3e0fc1780a3145e8b514a1d43685d0aa1341e832ab552aa146a8c516a294428750c790f11e13c05b0b496829c534a614b294524a414728c2e05b0b415c2b0558a914e2983e07b0f21e0340660c81782e85c0b41642c0570ac0c41801d03804808810),(recBits% 11 0x1f05e07c0517a2d4568a50da1742a83d06a0aab1552a9550a394628b514a2543a863c878cf016c2d25a0a714d296524a414628a2e05b8b61682b4560aa1522a0538a50f81ec3d0790d01983285e0ba1702d8590b015c2b0310600bc1702d03a0700d0190260480880f),(recBits% 11 0x3e0bc0f80a2f45a8a50da1942e84507a0cab155aa9550a354628b512a2143a8650a790f11e13c05b0b494e29852ca394628a2dc5b0b415c2b4558a915029c530a50f61e43c0680ce1982f05c0b61642c0570ac1541882e05a0740e01b03204c09011)]
theorem table15 : correct roots z15.1 d15 k15 = true := by decide +kernel
theorem single15 : fast roots z15.1 z15.2 d15 k15 1 = true := by decide +kernel
def q15 := quick z15.1 z15.2 d15 k15 2
theorem step15_0 : (pairRows.take 40).all q15 = true := by decide +kernel
theorem step15_1 : ((pairRows.drop 40).take 40).all q15 = true := by decide +kernel
theorem step15_2 : ((pairRows.drop 40).drop 40).all q15 = true := by decide +kernel
theorem double15 : fast roots z15.1 z15.2 d15 k15 2 = true := by
  change pairRows.all q15 = true
  apply joinRows 40 step15_0
  apply joinRows 40 step15_1
  exact step15_2

theorem tray15 : OddFour.Cells.check roots z15.1 z15.2 d15 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table15 single15 double15
theorem pass15 : certifyFull roots z15.1 z15.2 d15 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray15,by decide +kernel⟩
theorem ready15 : readyFull (base roots) (OddTwo.Small.colour z15.1) z15.2 := wordFull lab tri pass15
def batch : Palette := [z12, z13, z14, z15]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready12
  · exact ready13
  · exact ready14
  · exact ready15
end EFL13M33Three.QuadNine.OddFive.Cells.Y2.B12
