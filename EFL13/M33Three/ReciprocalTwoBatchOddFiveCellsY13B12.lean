module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y13.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [162, 196, 296, 336, 385]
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

def z12 : ℕ × Shade := ((recBits% 11 0x1c0f50aa04a182304205409624c45882414808891098024442c8290418424c430851081802884a092120230450640c0148280340500700c), 7)
def d12 : Data := ⟨![[(1, 1), (3, 8), (5, 5), (6, 0), (7, 2)], [(1, 2), (4, 0), (6, 6), (7, 1), (8, 4)], [(0, 4), (2, 0), (4, 8), (6, 2), (8, 1)], [(0, 2), (2, 6), (5, 3), (7, 5), (8, 0)]], ![[[66], [96], [96, 136]], [[258], [24, 258], [144, 258]], [[5], [20], [5, 66]], [[260], [3, 260]]]⟩
def k12 : Cache := ![(recBits% 11 0x68c517a2d4568a50ea1b43285ad35a4b45682ab554aa0f21e12d85a8b414e298524a394628a3d0798f11e02e05b8b41522a0530a50f81ec3d0670cc1943205e0ba1702d8590b015c2b0550800fc1e03606a0d01882f05a0881082003e0740e01b03404c09010),(recBits% 11 0x68bd16a2b45286d0b5a8b49682ac552aa0f21e13c05acb496829c534a5949290518a28f31e43c05c0b716c2d45a0a915029c530a50f81e83c0680ce1982f05d0b81642c0550800fc1f03d0780d81a8340660c41802f05a0841001f03a06c0d01902604808810),(recBits% 11 0x345e8b514a1b43285d0a5a8b4d68ad0558aad552a9550788f09e02d85a8b494e296528a494728c3d0798f11702dc5a0a915029c5307b0f21e0340640bc1742d85a0b21602b04007e0f81e03606a0d0198320620c0178220420800e01b02604808810),(recBits% 11 0x68bd14a1b432852d45a2b41562aa550790f19e13c05b0b596a2d25a0a714d29852ca51492905187a0f31e23c05c0b71682a4540a60f81ec3d0790f01a0338660bc1742e05b0b41642c0570800f81e03606a0cc1903005e0b8110210400780e81c03604c08810)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x702d409452865041281302189a88484905201222144248410620a3044909010a210310610a21402504808e0c4158260480680c80e), 1)
def d13 : Data := ⟨![[(3, 3), (4, 4), (6, 2), (7, 5), (8, 8)], [(1, 0), (5, 4), (6, 3), (7, 6), (8, 5)], [(0, 7), (1, 2), (5, 6), (7, 4), (8, 0)], [(2, 7), (5, 8), (6, 5), (7, 3), (8, 6)]], ![[[72]], [[96], [258]], [[3], [3, 96]], [[36], [36, 258]]]⟩
def k13 : Cache := ![(recBits% 11 0x1a2f45a8a50da1942d6a2d25a0ab1552a93c878cf09e02d85aca714d296528a494828c5147a0f31e02e05b0b51682a4540a714c1f03d87a0d019c3305e0b81682c0570aa1001f83d06a0d01983105e0b81102104007c0f01d03806c0d0190260480880f),(recBits% 11 0x1a2f45a8a50da16b51692d15a0ab1552a93c878cb616b2d0538a694b292518a28f41e63c8780b716c2d0548a814a1f03d0790f01a0338650c81742e05b0b21602b8560aa1001f83e07a0f01b0350680cc1802f05c0b41102003e0740e01b03404c09011),(recBits% 11 0x1a2d4568a50da194296a2d25a2aa954aa83c6784f016c2d45a4b414e29a530a494828c3d0798f01702dc5a8b41522a05307c0f61e43c0680ce198328640bc1742e05a0b21602b8560800fc1f03c06c0d41a0320620c01782e0440840f01c03606809811),(recBits% 11 0x68bd16a2b43285d0a5a8b4968aac554aa5541e43c6780b616b2d25a0a714d296520a31451e83cc790f01702dc548a714a1ec3d0790f01a0330650bc1742d85a0b21602b8550800fc1f03d06c0d41a0320620c01702d0420800f81d03806c0d0130240440800f)]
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
def z14 : ℕ × Shade := ((recBits% 11 0x703542a8328e08409810c498828a512a2120a203004288310520830860092122214310610c0120228440620c01502904c0900c817), 7)
def d14 : Data := ⟨![[(1, 5), (3, 2), (5, 4), (7, 3), (8, 0)], [(0, 6), (2, 4), (5, 3), (6, 2), (8, 5)], [(3, 4), (4, 8), (5, 0), (6, 3), (7, 6)], [(0, 1), (4, 4), (6, 8), (7, 0), (8, 2)]], ![[[258], [33, 258]], [[33], [36], [33, 260]], [[72], [72, 144]], [[144], [5, 144], [96, 144]]]⟩
def k14 : Cache := ![(recBits% 11 0xd17a2d4568a50ca16b51692d0558aa9541e43c6784f016b2d45a0a714d296524a414728c5147a0f31e22e05b8b51682a4540a50f81ec3d0780ce198328640bc1742e05b0b215c2b0550800f81e03606a0d01883005e0881082003a0700d81a03204808810),(recBits% 11 0x1a2f45a8a50da174296a2d25a2b41562ab554aa5541e43c2780b616a2d25a0a714c294524a39461e63c4780b816e2a45307c0f61e83c8780d019c330640bc1742e05b0b41642c0560800fc1e03606a0d01983005e0b81102003c0740e01b02604808810),(recBits% 11 0xd18a2f45a8ad14a1d43285d0a5a6b49682ab554aa4f21e13c05b0b494e29852ca494728c5147a0f31e02dc5a8b41522a0530a50f81ec3d0680ce1902f05d0b81682c8570aa1001f03d06a0d0198310600bc170220420800f81e03a0700d8190260480800f),(recBits% 11 0xd17a2d45686d0ca17429692d0558aa9549e43c6784b61692d0538a694a292520a30f41e63c8780b816e2d85a8b415029c5307c0f61e83c0680cc1902f05d0b81642c0570800fc1f03d0780d81a8340660c81883005e0b81082003e0780e81c03404c08810)]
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
def z15 : ℕ × Shade := ((recBits% 11 0x703604a872820940a812c4988b105149051198130042083105184304498850c418025049090114220320620a4130250480640c014), 7)
def d15 : Data := ⟨![[(0, 8), (1, 5), (4, 1), (6, 4), (7, 0)], [(1, 8), (4, 4), (5, 5), (7, 3), (8, 0)], [(2, 5), (5, 0), (6, 2), (7, 1), (8, 3)], [(0, 4), (3, 3), (6, 5), (7, 6), (8, 2)]], ![[[3], [66], [66, 136]], [], [[96], [5, 96]], [[65], [10, 65]]]⟩
def k15 : Cache := ![(recBits% 11 0x1a3145a8ad14a1d4368650a5a6b45682ab554aa4f21e23c2780b51692d0538a514928e5187a0f31e23c05c0b716c2d4548a814e2983e07b0f019c328640bc1742d0590b01582003f07c0f41e03606a0d0190310600bc170220420800f01d03806809011),(recBits% 11 0x345e8b514a1b43285ad45a4b41562aa552790f09e02d65a8b496829c534a614b292520a394628a3d0798f01702dc5a8a91502985287c0f61e0338660c81782e85c0b215c2a84007e0f81e83c06c0d41a0330620c01782e05a0881001f03a0700d81a03204808810),(recBits% 11 0x345e8b515a1b43285d0a5a8b45682ac554aa5541e33c05b0b596829c52ca5149290518a28f41e63c8780b816e2d8548a814a1f03d87a0f21a0338660bc1742e05b0b41602b8560aa1001f83e07a0d81a8330640c41802f05c0b41082003e0740d81a0260480880f),(recBits% 11 0xd17a2d4568650ba14b4968ad0558aa9541e43c6780b616b2d0538a694b294524a30f41e43c4780b816e2d85a8b415029c5307c0f61e0340670cc1943205e0ba1702d85a0b21602b84007c0f01a8340640c41802f0440841001e03a0700d81a02604808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y13.B12
