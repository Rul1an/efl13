module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y10.B4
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

def z4 : ℕ × Shade := ((recBits% 11 0xe12c2350e514a1941029c1242480830901122224408490820c410608c012424042861094124230450880c41802a05009c0c816), 0)
def d4 : Data := ⟨![[(2, 1), (4, 4), (5, 6), (7, 2), (8, 3)], [(0, 3), (3, 6), (5, 1), (6, 2), (7, 8)], [(1, 8), (3, 4), (6, 6), (7, 7), (8, 2)], [(0, 6), (1, 7), (4, 1), (7, 3), (8, 5)]], ![[[48], [6, 48]], [[9], [33], [72]], [[258], [68, 258]], [[17], [18], [144]]]⟩
def k4 : Cache := ![(recBits% 11 0x34368650aa1141e835055a8b49682ac554aa55416c2d65a8b49582ae558aa94d29852ca514929051ca31451e63c05c0b716a2b8568ab1542a4530a50f81e83c0680ce1982f05d0b41642c0570aa0fc1f03d06c0d41a0330640c41802f05c0b41102003e0740e01b),(recBits% 11 0x68750da1942e85509a1141e832d35a4b45682ab554aa0b61682b0558aa95429c530a594928e5187a0f31e22e05b8b51682b8568ab1542a45307c0f41e0340670cc1943205e0ba1702d0590b015c2b04007e0f81b0350680c81802f0440800f81e03a0700d81a),(recBits% 11 0x1a1b43284507a0d4156a2d25a2b41562aa5505b0b59682b0554aa14e29a52ca494828c5147a0f31e43c4780b816e2d85a8b415c2b4560ab15029c530a50f61e83c0680ce198328640bc1742d8590ae1582a84007e0f81e03606a0d01883005e0841001f03a0700d819),(recBits% 11 0x1a1b43285508a0f41968ad0558aa954aa82d85acb49682b055cab15429c530a514828e5187a0f11e02dc5b0b51682b8568ac1542a4540a714c1f03d8790f01a0338650c81782e8590b01001f03d0780d41a0320620c01782e0440841001e03a0700d81a)]
theorem table4 : correct roots z4.1 d4 k4 = true := by decide +kernel
theorem single4 : fast roots z4.1 z4.2 d4 k4 1 = true := by decide +kernel
def q4 := quick z4.1 z4.2 d4 k4 2
theorem step4_0 : (pairRows.take 40).all q4 = true := by decide +kernel
theorem step4_1 : ((pairRows.drop 40).take 40).all q4 = true := by decide +kernel
theorem step4_2 : ((pairRows.drop 40).drop 40).all q4 = true := by decide +kernel
theorem double4 : fast roots z4.1 z4.2 d4 k4 2 = true := by
  change pairRows.all q4 = true
  apply joinRows 40 step4_0
  apply joinRows 40 step4_1
  exact step4_2

theorem tray4 : OddFour.Cells.check roots z4.1 z4.2 d4 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4 single4 double4
theorem pass4 : certifyFull roots z4.1 z4.2 d4 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray4,by decide +kernel⟩
theorem ready4 : readyFull (base roots) (OddTwo.Small.colour z4.1) z4.2 := wordFull lab tri pass4
def z5 : ℕ × Shade := ((recBits% 11 0xe12a83502514a194102a04c0470090511922242444851062083086089311221831060096118228440620c0140250340600b015), 2)
def d5 : Data := ⟨![[(4, 4), (5, 3), (6, 0), (7, 6), (8, 5)], [(1, 3), (3, 0), (4, 1), (7, 7), (8, 8)], [(2, 1), (3, 4), (6, 7), (7, 3), (8, 0)], [(0, 3), (1, 7), (5, 0), (6, 8), (7, 5)]], ![[[48], [48, 65]], [[10], [18], [136]], [[12]], [[65]]]⟩
def k5 : Cache := ![(recBits% 11 0x1a1942e85508a0f41a82ad45a4b45562aa552aa0b61692d0560ab9552a8538a694b290518a28f41e42e05b8b61682b8568ac1542a4540a70f61e83c8680ce1942f05d0b816c2c8580ae1582003f07c0f01b0350680cc190310600bc1702d0420800f81e03a06c0d019),(recBits% 11 0x34368650ba1141a82ad45a2b41552a82d85acb51682b055cab1552a8538a694c296524a414728c5147a0f31e23c05b8b616a2d0570ad1582ac548a814e2985287c0f61e0340670c81742d8590ac1542003f07c0d81a8310600bc168220420800f81d03806c0d019),(recBits% 11 0x686d0ca1742a84507a0cb51692d15a0ab1552a82d85acb41582ae554a714d294524a414628a3d0798f21e23c05c0b716c2d4570ad1582ac550a915029c5287c0f61e83c0670cc1942f05d0b816c2d0590b01582a84007c0d81a8340620c01782d0440841001f03a0700d81a),(recBits% 11 0x68750da1942a84d08a0f41969ad25a2b41552a95505b0b51692d0560ab1552a8538a614a28e5187a0f31e23c05c0b51682b8568aa1522a05307b0f41e43c0680ce1943205e0b81682c8580ae1001f83e07a0d81a8340640c41802f05c0841001e03a0700d81a)]
theorem table5 : correct roots z5.1 d5 k5 = true := by decide +kernel
theorem single5 : fast roots z5.1 z5.2 d5 k5 1 = true := by decide +kernel
def q5 := quick z5.1 z5.2 d5 k5 2
theorem step5_0 : (pairRows.take 40).all q5 = true := by decide +kernel
theorem step5_1 : ((pairRows.drop 40).take 40).all q5 = true := by decide +kernel
theorem step5_2 : ((pairRows.drop 40).drop 40).all q5 = true := by decide +kernel
theorem double5 : fast roots z5.1 z5.2 d5 k5 2 = true := by
  change pairRows.all q5 = true
  apply joinRows 40 step5_0
  apply joinRows 40 step5_1
  exact step5_2

theorem tray5 : OddFour.Cells.check roots z5.1 z5.2 d5 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table5 single5 double5
theorem pass5 : certifyFull roots z5.1 z5.2 d5 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray5,by decide +kernel⟩
theorem ready5 : readyFull (base roots) (OddTwo.Small.colour z5.1) z5.2 := wordFull lab tri pass5
def z6 : ℕ × Shade := ((recBits% 11 0x709611a8550250ca0815015c0a4341c8350612224244c841061802484508910e188290510a0124190300560900a814), 4)
def d6 : Data := ⟨![[(0, 6), (4, 3), (5, 7), (7, 5), (8, 0)], [(1, 5), (2, 2), (5, 0), (6, 7), (8, 1)], [(0, 5), (4, 6), (6, 3), (7, 1), (8, 7)], [(2, 1), (3, 2), (5, 5), (6, 0), (7, 3)]], ![[[17]], [[6], [66]], [], [[12], [136], [48, 136]]]⟩
def k6 : Cache := ![(recBits% 11 0xd0da1942e85508a0f4196a2d25a0aa954aa82d85acb51692b055cab1552a8538a694c296528a494828e5187a0f31e02e05b8b51682b8568ab1522a05307c0f61e83c0680ce1902f05d0b81682c0570800f81e83c06c0d41a0330640c41802f05c0841001f03c0740e01b),(recBits% 11 0xd0da1942e84507a0ab5169ad25a2b41562ab552aa0b616a2d25a0ac1562a8530a594928e518a28f31e23c05c0b71682b8568ab1522a0530a50f81ec3d0790f01a0330640bc1742e0590b01582a84007e0f81b0350680cc1802f05c0b41102103a0700d819),(recBits% 11 0xd0da1942e85508a0f4196a2d25a0ab1552a95505b0b59682b055caa95429c52ca51492905187a0f21e02e05b8b616a2d0570ad1582a8548a814e2983e07b0f41e0338660c81782e85c0b41642c0570800fc1f03d06c0d41a0330640c41782e0440841001f03c0740e01a),(recBits% 11 0xd0ea1b43285d0aa1342283d055a6b4968ad0554aa0b616a2d0560ab15529c530a594928e518a28f41e63c45c0b716a2b8568ab1542a4540a614a1f03d87a0f01a0338660ca1782e85c0b41642b8560aa1001f83606a0d0190310600bc1102003e0700d81a)]
theorem table6 : correct roots z6.1 d6 k6 = true := by decide +kernel
theorem single6 : fast roots z6.1 z6.2 d6 k6 1 = true := by decide +kernel
def q6 := quick z6.1 z6.2 d6 k6 2
theorem step6_0 : (pairRows.take 40).all q6 = true := by decide +kernel
theorem step6_1 : ((pairRows.drop 40).take 40).all q6 = true := by decide +kernel
theorem step6_2 : ((pairRows.drop 40).drop 40).all q6 = true := by decide +kernel
theorem double6 : fast roots z6.1 z6.2 d6 k6 2 = true := by
  change pairRows.all q6 = true
  apply joinRows 40 step6_0
  apply joinRows 40 step6_1
  exact step6_2

theorem tray6 : OddFour.Cells.check roots z6.1 z6.2 d6 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table6 single6 double6
theorem pass6 : certifyFull roots z6.1 z6.2 d6 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray6,by decide +kernel⟩
theorem ready6 : readyFull (base roots) (OddTwo.Small.colour z6.1) z6.2 := wordFull lab tri pass6
def z7 : ℕ × Shade := ((recBits% 11 0x1c238425140880d016023834828891020e41a488909122144248410418024848890112220430840c4184300520a0128228440600ac12819), 1)
def d7 : Data := ⟨![[(1, 5), (2, 6), (4, 8), (7, 0), (8, 2)], [(2, 8), (3, 0), (4, 6), (6, 3), (8, 5)], [(3, 3), (5, 2), (6, 5), (7, 7), (8, 8)], [(0, 8), (1, 0), (5, 6), (6, 2), (7, 4)]], ![[[6], [20], [144]], [[20], [72], [20, 72]], [[136]], []]⟩
def k7 : Cache := ![(recBits% 11 0x686d0ca1742283d06a0ab45682ac554aa4b616b2d45a0ac1572ac550a714d29852ca494828e518a28f41e63c4780b816e2d85a0ae15a2b0558a915029c5307c0f61e43c0680ce1782e85b0b21602b0550800fc1f03c06c0d41983005e0b8168210400740d819),(recBits% 11 0xd0da1942e85508a0f41a82ad45a6b45682ab554aa0b61682b0558aa94e29852ca514928e518a28f41e63c4780b816e2d85a8ae1582ac550a814e2985287c0f61e0338650bc1742d85a0b21582a84007e0f81b0350680c41802f05a0881082003e0740e01b),(recBits% 11 0x686d0ca1742a83d06a0ab51692d0558aa4b616b2d2560ab9552a8538a594a292520a31451e83cc790f01702d85a0ae15a2b0548a814a1f03d0790d019c328640bc1742e05b0b41642c0570ac1001f83e07a0d41a0330620c0178220420800f01d03806c0d019),(recBits% 11 0x343a86d0ca1542684507a0cb4968ad0556aa954aa82d85a4b41562aa550a714c294524a39461e83cc788f01702dc5a8b415c2b4550a91502983e07b0f41e43c0680ce198328640ba1702d0590b015c2b04007e0f81e83c06c0d41a03105e0b81102003c0740e01b)]
theorem table7 : correct roots z7.1 d7 k7 = true := by decide +kernel
theorem single7 : fast roots z7.1 z7.2 d7 k7 1 = true := by decide +kernel
def q7 := quick z7.1 z7.2 d7 k7 2
theorem step7_0 : (pairRows.take 40).all q7 = true := by decide +kernel
theorem step7_1 : ((pairRows.drop 40).take 40).all q7 = true := by decide +kernel
theorem step7_2 : ((pairRows.drop 40).drop 40).all q7 = true := by decide +kernel
theorem double7 : fast roots z7.1 z7.2 d7 k7 2 = true := by
  change pairRows.all q7 = true
  apply joinRows 40 step7_0
  apply joinRows 40 step7_1
  exact step7_2

theorem tray7 : OddFour.Cells.check roots z7.1 z7.2 d7 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table7 single7 double7
theorem pass7 : certifyFull roots z7.1 z7.2 d7 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray7,by decide +kernel⟩
theorem ready7 : readyFull (base roots) (OddTwo.Small.colour z7.1) z7.2 := wordFull lab tri pass7
def batch : Palette := [z4, z5, z6, z7]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready4
  · exact ready5
  · exact ready6
  · exact ready7
end EFL13M33Three.QuadNine.OddFive.Cells.Y10.B4
