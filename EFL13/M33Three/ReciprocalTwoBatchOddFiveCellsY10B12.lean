module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y10.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [131, 224, 296, 336, 388]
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

def z12 : ℕ × Shade := ((recBits% 11 0x1c25842a1ca1810e09c0a414808810712224248084905208308490911202102804a092118228440640a41402604806c0b015), 0)
def d12 : Data := ⟨![[(1, 7), (2, 3), (5, 5), (7, 8), (8, 4)], [(2, 2), (3, 8), (4, 5), (6, 4), (8, 3)], [(0, 2), (3, 6), (5, 8), (6, 1), (8, 7)], [(0, 8), (1, 5), (4, 2), (5, 3), (8, 6)]], ![[[6], [36], [6, 48]], [[12], [12, 144]], [[33], [72], [33, 72]], [[18], [18, 33], [18, 65]]]⟩
def k12 : Cache := ![(recBits% 11 0x34368650ba1141e835055a8b49682ac554aa55416c2d65a8b49582ae558aa14e29a530a594929051ca28f31e23c05c0b715c2b4558a91502985287c0f61e83c8780d019c330640bc1742e05b0b21602b85607e0f81e03606a0d01883005c0b41102003a0700d819),(recBits% 11 0xd0da1942e85508a0f41a82ad35a2b41562ab554aa0b616a2d0560ab15529c530a594728c5147a0f11e02e05b8b616a2b8568ac1562a8548a814e2985287c0f61e0340670ca1782e85b0b41642c0560aa1001f0350680c81883005a0881082003a0700d81a),(recBits% 11 0x1a1942e85508a0f4196a2d35a4b45682ac554aa0b51682b0558aa95429c530a594928e5187a0f31e23c05b8b51682b8568ab1542a45307c0f61e83c0680cc1943205e0ba1702d0580ae1582003f07c0f01b0350680c81883005e0881081f03c0740e01b),(recBits% 11 0xd0da1942a84507a0cb5168ad0558aad552a95505b0b596a2d25a0ac1572ac554aa14e29a528a494728c3d0788f01702d85a8b415c2b0550a914e2983e07b0f21e0340670ca1902e85a0b21602b04007e0f81e83c06c0d0190310600bc110210400700d81a)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x1c2350aa0d40817011c024248288906a0c2424808910620a30c48890112218420620c0120230330540a41281a0300580a814), 0)
def d13 : Data := ⟨![[(0, 8), (2, 6), (6, 2), (7, 7), (8, 3)], [(3, 1), (4, 2), (5, 7), (6, 8), (8, 5)], [(2, 1), (3, 7), (5, 4), (7, 5), (8, 6)], [(1, 7), (5, 6), (6, 5), (7, 8), (8, 4)]], ![[[5], [65], [5, 72]], [[24], [48], [48, 257]], [[136], [136, 257]], [[258], [33, 258], [65, 258]]]⟩
def k13 : Cache := ![(recBits% 11 0x686d0ca1742283d065a8b49682ac554aa55416b2d25a0ac1572a8538a694b294524a40f41e63c8788b716c2d0570ad1562a8548a814e2983e07b0f41e43c0680ce1983205e0ba1702d85a0b21602b8560800fc1f03606a0d0190310600b8110210400780e81b),(recBits% 11 0x1a1942e85508a0f4196a2d35a4b41562ab554aa4b616a2d2560ab1552a8538a614b294524a394628a3d0780b816e2d45a0ae15a2a8540a614a1ec3d0680ce1983205e0ba1702c8580ae1542003e07a0d81a8340660c41802f0420800f81e03a0700d019),(recBits% 11 0xd0da1942e85508a0f419692d15a0ab15416c2d65a8b41582ae554a714d29852ca514828e518a28f41e63c4780b816e2d4570ad1562a8548a614a1f03d0780d019c330650bc1742e05b0b21602b0550800fc1f0350680c81883005e0b41102003e0740e01b),(recBits% 11 0x68650ba1141e835055a8b49682aa552aa0b616b2d25a0ab9552a8538a694b292520a28f41e43c05c0b716c2d0570ad1582a4540a50f81ec3c8780d019c330650c81782e85c0b61602b8560aa1001f03d0780d81a8340620c01782e05a0881081f03a0700d81a)]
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
def z14 : ℕ × Shade := ((recBits% 11 0xe119452860540770490111a0d41848890113210418828c11802484808610a210310610c01482884b08c110190290480680c818), 0)
def d14 : Data := ⟨![[(2, 3), (4, 4), (5, 1), (6, 2), (8, 5)], [(0, 2), (2, 1), (6, 3), (7, 5), (8, 7)], [(1, 6), (3, 3), (5, 2), (6, 7), (8, 1)], [(1, 5), (4, 2), (5, 8), (7, 7), (8, 3)]], ![[[36], [48], [48, 72]], [], [[10], [66], [48, 66]], [[18], [48], [6, 48]]]⟩
def k14 : Cache := ![(recBits% 11 0xd0da1942a84507a0d4156a2d35a0ab155aaa552aa0b51692d0560ab15529c52ca514928e518a28f41e62dc5a8ae15a2ac550a91502985287c0f61e83c0680ce1982f05d0b81682c0570aa1001f83e06c0d0198320620c01702d0440841001f03a0700d81a),(recBits% 11 0x686d0ca1742a84507a0cb51692d0558aa954aa82d85a4b41582ae550a714d294524a41461e83cc788f01702d85a0ae15a2b0558aa15029c5307b0f41e43c0680ce1983205e0ba1702d85a0b215c2b04007e0f81e03606a0d0198310600bc1082003c0740e01b),(recBits% 11 0xd0da1942e84507a0d41569ad25a2b41562ab554aa0b616a2d0560ab1552a8530a594928e5187a0f31e02e05b8b51682b8568ab1522985287c0f41e0340670cc1942f05d0b816c2c8580ae1582a84007e0f81e03606a0c01782d0440800f81d03806c0d019),(recBits% 11 0xd0da1942e84506a0ab51692d0558aa55416c2d65a8b49582ae554aa14e29a530a594929051ca31451e63c05c0b716a2b8568ab1522985287c0f41e0340670cc1902f05d0b21602b84007e0f81e83c06c0d41a0310600bc1702d0440800f81d03806c0d019)]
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
def z15 : ℕ × Shade := ((recBits% 11 0x709610a8702a04c0880b011c138170088910a0d2424808810a20c410610c0126228448860c41442804808c1141882b0480580a814), 5)
def d15 : Data := ⟨![[(4, 2), (5, 3), (6, 6), (7, 4), (8, 1)], [(1, 3), (5, 2), (6, 0), (7, 1), (8, 4)], [(0, 8), (4, 7), (6, 2), (7, 3), (8, 6)], [(0, 0), (2, 6), (5, 1), (7, 8), (8, 2)]], ![[], [[66]], [[17], [257], [17, 72]], [[36], [36, 257]]]⟩
def k15 : Cache := ![(recBits% 11 0x686d0ca1742a84507a0ab51692d1558aa55416c2d65a0ab9552a8538a594a292520a31451e83cc790b816e2d85a0ae15a2a8548a714a1f03d0790d019c3305d0b816c2c8580ac1001f83e07a0d81a8340660c81802f05c0b41102104007c0f01d03806c0d019),(recBits% 11 0x34368650ba1141e832d45a2b41562aa552aa0b616b2d2560aa95429a52ca494828c5147a0f31e43c05c0b716c2d0570ad1582a0538a50f61e83c8780d019c330650bc1702d8590b015c2b0550800fc1f03c06c0d41a0330620bc1702d0440840f81d03806c0d019),(recBits% 11 0x686d0ca1541e832d45a4b41552a95505b0b49682b055caa95429c534a594a292520a30f41e63c8780b816e2d85a8ad1582ac550a915029c5307c0f61e83c0680cc1902f05d0b81682c0570800fc1e83c06c0d41a0330620c01782e0440841001f03c0740e01b),(recBits% 11 0x686d0ca1742a84507a0cb51692d1558aa95416c2d65a8b49682b055caa14e29a530a594a292520a39461e83cc788f01702d0570ad1542a4540a60f81ec3d0790f01a0338660c81782e85b0b41642c05707e0f81e0360680cc190310600b8110210400740e01b)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y10.B12
