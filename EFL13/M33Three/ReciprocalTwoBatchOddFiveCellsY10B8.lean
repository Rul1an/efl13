module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y10.B8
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

def z8 : ℕ × Shade := ((recBits% 11 0xe13a85506a04a08130192022241a83090911220428841041843044908a11222043851094118220320600a81482604a0900b015), 1)
def d8 : Data := ⟨![[(0, 0), (1, 8), (5, 2), (7, 6), (8, 5)], [(3, 3), (4, 8), (5, 5), (6, 6), (7, 7)], [(0, 2), (5, 3), (6, 4), (7, 5), (8, 0)], [(2, 7), (3, 8), (4, 3), (7, 2), (8, 6)]], ![[[33], [258], [5, 258]], [[48], [9, 48], [48, 136]], [[257]], [[20], [10, 20]]]⟩
def k8 : Cache := ![(recBits% 11 0xd0da1542283d065a8b4968ad0558aa954aa82d85acb49682b055cab1552a8534a614a292520a39461e83c4780b816e2d45a0ae15a2a8548a80f81ec3d0790d019c328640bc1742e05a0b015c2b03f07c0f41e0360680c81883005e0b8110210400740d81a),(recBits% 11 0xd0ea1b43285d0aa1342283d06a0ab4d692d0556aa95496c2d45a4ac1562aa538a594a29251ca31451e83c05c0b716a2d0568ab1542a4540a50f81ec3d0680ce1983205e0ba1702d0590b01542003f07a0d81a0330600bc170220420800f81e03a06c0d019),(recBits% 11 0x686d0ca17422832d45a4b45682ac552aa0b616b2d2560ab95429c52ca51492905187a0f31e43c05c0b71682b8568ac1542a4540a70f61e83c8780d019c330650bc1742d85a0b215c2b04007c0f41e03606a0d0198320620c01782e0420800f81e03a0700d81a),(recBits% 11 0xd0ca1742a84507a0d4156a2d15a0ab1552a82d85a8b41582ae554a714d29852ca514929051ca31451e63c4780b816e2d85a8ae15a2b0558a915029c5287c0f61e0340650bc1742d85a0b21602b0550800fc1f0350680c81883005e0881082003e0700d81a)]
theorem table8 : correct roots z8.1 d8 k8 = true := by decide +kernel
theorem single8 : fast roots z8.1 z8.2 d8 k8 1 = true := by decide +kernel
def q8 := quick z8.1 z8.2 d8 k8 2
theorem step8_0 : (pairRows.take 40).all q8 = true := by decide +kernel
theorem step8_1 : ((pairRows.drop 40).take 40).all q8 = true := by decide +kernel
theorem step8_2 : ((pairRows.drop 40).drop 40).all q8 = true := by decide +kernel
theorem double8 : fast roots z8.1 z8.2 d8 k8 2 = true := by
  change pairRows.all q8 = true
  apply joinRows 40 step8_0
  apply joinRows 40 step8_1
  exact step8_2

theorem tray8 : OddFour.Cells.check roots z8.1 z8.2 d8 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table8 single8 double8
theorem pass8 : certifyFull roots z8.1 z8.2 d8 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray8,by decide +kernel⟩
theorem ready8 : readyFull (base roots) (OddTwo.Small.colour z8.1) z8.2 := wordFull lab tri pass8
def z9 : ℕ × Shade := ((recBits% 11 0x709d4081502202b8270090920a40444885071212404488510920c414820c21822444808a112220420610a4140228440640c41802804e0640b015), 6)
def d9 : Data := ⟨![[(3, 4), (4, 8), (5, 2), (7, 0), (8, 7)], [(3, 5), (4, 4), (5, 8), (6, 0), (8, 3)], [(1, 3), (2, 0), (6, 8), (7, 1), (8, 4)], [(0, 5), (1, 8), (2, 1), (5, 4), (7, 2)]], ![[[24], [144]], [[72]], [[68], [10, 68]], [[6], [33], [6, 33]]]⟩
def k9 : Cache := ![(recBits% 11 0x34368650ba15422835055a4b41562aa5525b0b596a2d2560ab9562aa538a694c296528a414728c5147a0f31e02e05b8b51682b4558aa1522a0530a50f81ec340670cc1902f05c0b41642c0570aa0fc1f03d06c0d41a0330620c01782204207c0f01d03806c0d019),(recBits% 11 0x34368650ba1141e835055a8b4d692d0558aad552a92d45a4ac1562a8538a614b294524a394628a3d0798f016e2d45a0ae15a2ac550a91502985287c0f61e8340670cc1782e05a0b015c2a84007e0f81e83606a0d0198310600b81102104007c0f01d03806c0d019),(recBits% 11 0xd0da1942e84507a0d4156a2d25a2b41562aa552aa0b616b2d255caa14e29a52ca494828c5147a0f31e43c4780b816e2d8570ad1582ac548a714c2943e07b0f41e43c0680ce1983205e0ba1702c8580ae1582003f07c0f01b0340660c41802e05a0881082003a0700d819),(recBits% 11 0x1a1d43686508a0f41969ad25a2b4155aaa552aa0b616b2d45a4b41582aa550a714d298528a494828e5187a0f21e23c05c0b51682b8560aa1522983d87a0f21e0340670ca1782e85c0b41642c0570ac1001f83d0780d81a8320620c01782103c0740e01a)]
theorem table9 : correct roots z9.1 d9 k9 = true := by decide +kernel
theorem single9 : fast roots z9.1 z9.2 d9 k9 1 = true := by decide +kernel
def q9 := quick z9.1 z9.2 d9 k9 2
theorem step9_0 : (pairRows.take 40).all q9 = true := by decide +kernel
theorem step9_1 : ((pairRows.drop 40).take 40).all q9 = true := by decide +kernel
theorem step9_2 : ((pairRows.drop 40).drop 40).all q9 = true := by decide +kernel
theorem double9 : fast roots z9.1 z9.2 d9 k9 2 = true := by
  change pairRows.all q9 = true
  apply joinRows 40 step9_0
  apply joinRows 40 step9_1
  exact step9_2

theorem tray9 : OddFour.Cells.check roots z9.1 z9.2 d9 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table9 single9 double9
theorem pass9 : certifyFull roots z9.1 z9.2 d9 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray9,by decide +kernel⟩
theorem ready9 : readyFull (base roots) (OddTwo.Small.colour z9.1) z9.2 := wordFull lab tri pass9
def z10 : ℕ × Shade := ((recBits% 11 0x384b085429452865040980ee0d202214408390692224044888905122228428840c21442804b08c110190280340640c014), 2)
def d10 : Data := ⟨![[(1, 3), (2, 8), (5, 6), (6, 7), (8, 1)], [(2, 0), (3, 8), (4, 7), (5, 1), (8, 6)], [(0, 7), (1, 5), (3, 6), (7, 4), (8, 3)], [(0, 4), (4, 6), (6, 1), (7, 7), (8, 0)]], ![[[6], [68], [10, 68]], [[48], [48, 257]], [[136], [6, 136], [17, 136]], [[144], [9, 144], [144, 257]]]⟩
def k10 : Cache := ![(recBits% 11 0xd0da1942e84507a0ab4d692d15a0ab155aaa5525b0b51692d0560aa14e29852ca494728c5147a0f31e23c05c0b71682b8568ab1522a05307c0f61e83c8780d019c3305e0ba1702c8580ae1582a84007e0f81e0350680cc1883005e0b8168220400700d819),(recBits% 11 0x34368650ba1542283d055a8b45682ac556aa95416c2d65a8b41572ac554a714d29852ca494828e518a28f41e22e05b0b515c2b0558aa15229c530a50f81ec3c0680ce1942f05d0b41642c0560aa1001f83e06c0d0190310600bc1102103e0740d81a),(recBits% 11 0x686d0ca1542283d065a8b4968ad0552aa0b616b2d0560ab9552a8538a694c294524a414728c3d0798f21e23c05c0b716c2d45a0ae1582a8540a714c1f03d8790f019c330650c81782e85c0b41642c0570800f41e03606a0c81883005c0881082003a0700d81a),(recBits% 11 0x34368650ba1542283d065a8b41562aa552aa0b616b2d25a0ac1572a8534a594a292520a30f31e43c05c0b716c2d45a0ae15a2b0558a915029c5307c0f61e83c0680ce1983205e0ba1702d0590b015c2003f07c0f41b0350660c81802f05c0881001f03c0740e01a)]
theorem table10 : correct roots z10.1 d10 k10 = true := by decide +kernel
theorem single10 : fast roots z10.1 z10.2 d10 k10 1 = true := by decide +kernel
def q10 := quick z10.1 z10.2 d10 k10 2
theorem step10_0 : (pairRows.take 40).all q10 = true := by decide +kernel
theorem step10_1 : ((pairRows.drop 40).take 40).all q10 = true := by decide +kernel
theorem step10_2 : ((pairRows.drop 40).drop 40).all q10 = true := by decide +kernel
theorem double10 : fast roots z10.1 z10.2 d10 k10 2 = true := by
  change pairRows.all q10 = true
  apply joinRows 40 step10_0
  apply joinRows 40 step10_1
  exact step10_2

theorem tray10 : OddFour.Cells.check roots z10.1 z10.2 d10 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table10 single10 double10
theorem pass10 : certifyFull roots z10.1 z10.2 d10 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray10,by decide +kernel⟩
theorem ready10 : readyFull (base roots) (OddTwo.Small.colour z10.1) z10.2 := wordFull lab tri pass10
def z11 : ℕ × Shade := ((recBits% 11 0x70961194528205409811015c0a40446835061202244288410620a41061092122240458620c21802984908c1141883004c0600b014), 7)
def d11 : Data := ⟨![[(1, 4), (4, 5), (5, 6), (6, 3), (7, 0)], [(0, 1), (2, 2), (5, 3), (6, 6), (7, 5)], [(1, 6), (3, 2), (4, 3), (6, 8), (8, 4)], [(2, 0), (3, 6), (5, 1), (7, 4), (8, 8)]], ![[[48], [66], [33, 66]], [[5]], [[18], [18, 68]], [[136], [6, 136], [33, 136]]]⟩
def k11 : Cache := ![(recBits% 11 0x68750da1942e84d08a0f41a82ad35a4b4155aaa552aa0b616a2d25a0ac1562aa538a614928e518a28f41e62e05b8b51682b8568ab1502985287c0f61e83c0680ce1983205e0ba1702c8580aa1001f03d0780d41a0330620c01782e0440841001f03a0700d819),(recBits% 11 0x68750da1942e85509a1141d69ad25a2aad552a95505b0b51692b0558aa14c296528a494728c3d0798f11e02e05b8b415c2b4558aa1522a05307c0f61e83c8780d019c330640bc1742e05a0b215c2b04007e0f01b0350680cc190310600bc170220420800e01b),(recBits% 11 0x34368650ba1141e82ad45a6b45682ac554aa0b616a2d0558aa95429c530a594928e518a28f31e23c05c0b716c2d45a0ae1582ac548a814e2985287c0f61e0340650c81782e8590b01582003f0780d81a8340600bc168220420800f81d03806c0d019),(recBits% 11 0xd0da1942e85508a0f41a82ad45a2b41552a82d85acb41582ac554a714d29852ca514929051ca31451e83c4780b816e2d4568ab1542a4540a60f81ec3d0780ce1983285e0ba1702d85a0b21602b8550800fc1f03606a0d01882f05a0881081f03a0700d81a)]
theorem table11 : correct roots z11.1 d11 k11 = true := by decide +kernel
theorem single11 : fast roots z11.1 z11.2 d11 k11 1 = true := by decide +kernel
def q11 := quick z11.1 z11.2 d11 k11 2
theorem step11_0 : (pairRows.take 40).all q11 = true := by decide +kernel
theorem step11_1 : ((pairRows.drop 40).take 40).all q11 = true := by decide +kernel
theorem step11_2 : ((pairRows.drop 40).drop 40).all q11 = true := by decide +kernel
theorem double11 : fast roots z11.1 z11.2 d11 k11 2 = true := by
  change pairRows.all q11 = true
  apply joinRows 40 step11_0
  apply joinRows 40 step11_1
  exact step11_2

theorem tray11 : OddFour.Cells.check roots z11.1 z11.2 d11 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table11 single11 double11
theorem pass11 : certifyFull roots z11.1 z11.2 d11 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray11,by decide +kernel⟩
theorem ready11 : readyFull (base roots) (OddTwo.Small.colour z11.1) z11.2 := wordFull lab tri pass11
def batch : Palette := [z8, z9, z10, z11]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready8
  · exact ready9
  · exact ready10
  · exact ready11
end EFL13M33Three.QuadNine.OddFive.Cells.Y10.B8
