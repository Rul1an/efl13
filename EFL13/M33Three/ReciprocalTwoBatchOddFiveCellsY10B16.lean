module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y10.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0x384ea14a081502604381484901112214408390692224044888910212420838c1180228430840a41442404608a110188300560940c816), 7)
def d16 : Data := ⟨![[(1, 0), (2, 5), (6, 6), (7, 1), (8, 2)], [(0, 3), (3, 6), (6, 1), (7, 0), (8, 5)], [(1, 5), (2, 1), (5, 8), (7, 4), (8, 6)], [(0, 1), (3, 4), (4, 8), (5, 6), (8, 3)]], ![[[6]], [[72], [257], [72, 257]], [[34], [20, 34]], [[48], [5, 48], [9, 48]]]⟩
def k16 : Cache := ![(recBits% 11 0x34368650ba1141e832d45a4b41562aa552aa0b616b2d0560ab95429c534a5949290518a28f41e63c8788f01702dc5b0ae15a2b0558a915029c5287c0f61e83c8680ce1902f05c0b61642c0570ac1542003f07c0f01b0350680cc1802f05c0b41082003a0700d819),(recBits% 11 0x686d0ca1742a83d065a4b45682ac554aa0b59682b055caa95429c534a59492905187a0f31e43c45c0b616a2d0570ad1582ac550a814e2983e07a0f01a0338660c81782e85b0b41642c0570ac1001f83e06c0d41a0320620c0178220420800f81e03a0700d81a),(recBits% 11 0x1a1b43285d08a0f41a82ad45a4b45562aa552aa0b616b2d45a4ac1572ac550a714d29852ca494828c5147a0f31e23c05c0b71682b8558a91502983e07b0f41e43c0670cc1902f05d0b81642c0570ac1542003f07c0f01b0350660c41802f05c0b4110210400740d819),(recBits% 11 0x1a1b43285d0aa1141e832d45a6b45682ac556aa95416c2d65a8b41582ae558aa95429a530a594a292520a30f11e02e05b0b51682b8560aa15229c5307c0f61e0340650c81782e85b0b21602b03f07c0f01b0350640c41802f0440841001f03c0740e01b)]
theorem table16 : correct roots z16.1 d16 k16 = true := by decide +kernel
theorem single16 : fast roots z16.1 z16.2 d16 k16 1 = true := by decide +kernel
def q16 := quick z16.1 z16.2 d16 k16 2
theorem step16_0 : (pairRows.take 40).all q16 = true := by decide +kernel
theorem step16_1 : ((pairRows.drop 40).take 40).all q16 = true := by decide +kernel
theorem step16_2 : ((pairRows.drop 40).drop 40).all q16 = true := by decide +kernel
theorem double16 : fast roots z16.1 z16.2 d16 k16 2 = true := by
  change pairRows.all q16 = true
  apply joinRows 40 step16_0
  apply joinRows 40 step16_1
  exact step16_2

theorem tray16 : OddFour.Cells.check roots z16.1 z16.2 d16 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table16 single16 double16
theorem pass16 : certifyFull roots z16.1 z16.2 d16 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray16,by decide +kernel⟩
theorem ready16 : readyFull (base roots) (OddTwo.Small.colour z16.1) z16.2 := wordFull lab tri pass16
def z17 : ℕ × Shade := ((recBits% 11 0xe11c215065140880d016023804849051122144048c891112144248410618622444086108188300520a2140250450880c01482604a0680c017), 3)
def d17 : Data := ⟨![[(2, 2), (4, 0), (5, 6), (7, 4), (8, 5)], [(0, 1), (3, 0), (5, 2), (7, 5), (8, 6)], [(0, 2), (1, 6), (2, 4), (5, 7), (7, 8)], [(1, 8), (4, 1), (6, 5), (7, 2), (8, 0)]], ![[[36], [144], [6, 144]], [[9], [33]], [[5], [5, 66]], [[258]]]⟩
def k17 : Cache := ![(recBits% 11 0x34368650ba1542283d06a0ab51682ac554aa55416c2d65a8b49682b055caa94e29a530a594a29251ca31451e83cc780b816e2b8568ab1542a0530a50f61e83c0680ce1982f05c0b41642c0570aa1001f83e07a0d81a8340660c41802e05a0841001f03a0700d81a),(recBits% 11 0x34368650ba1141e832d25a2b41562aa5505b0b596a2d055cab1552a8538a694c296528a494828e5187a0f31e23c05c0b71682b8568ab1542a45307c0f41e0340670cc1943205e0ba1702d85a0b21602b8560800fc1f03606a0c81802f0440800f81e03a0700d81a),(recBits% 11 0x1a1d4368650aa1341e832d35a4b41552a95505acb51692d0560ab95429c530a5149290518790f11e02e05a8b415c2b0550a914e2983e07b0f41e43c0680ca1902f05d0b41642c0570ac1001f83d0780d81a8340620c0178220420780e01a),(recBits% 11 0x343686508a0f41a82ad45a4b41562aa552aa0b616b2d2560ab9552a8538a694b292520a31451e83cc790b716c2d45a0ae15a2b0558a91502985287c0f61e0340670cc1902f05d0b81642c0570aa1001f83e0780d81a0330620c01782e05a0881081f03a0700d81a)]
theorem table17 : correct roots z17.1 d17 k17 = true := by decide +kernel
theorem single17 : fast roots z17.1 z17.2 d17 k17 1 = true := by decide +kernel
def q17 := quick z17.1 z17.2 d17 k17 2
theorem step17_0 : (pairRows.take 40).all q17 = true := by decide +kernel
theorem step17_1 : ((pairRows.drop 40).take 40).all q17 = true := by decide +kernel
theorem step17_2 : ((pairRows.drop 40).drop 40).all q17 = true := by decide +kernel
theorem double17 : fast roots z17.1 z17.2 d17 k17 2 = true := by
  change pairRows.all q17 = true
  apply joinRows 40 step17_0
  apply joinRows 40 step17_1
  exact step17_2

theorem tray17 : OddFour.Cells.check roots z17.1 z17.2 d17 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17 single17 double17
theorem pass17 : certifyFull roots z17.1 z17.2 d17 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray17,by decide +kernel⟩
theorem ready17 : readyFull (base roots) (OddTwo.Small.colour z17.1) z17.2 := wordFull lab tri pass17
def z18 : ℕ × Shade := ((recBits% 11 0x1c2350e05406808e09c0b8048088910a0d41848490110214420828c21802444808b10c214310520a212419030050098128240340640c016), 3)
def d18 : Data := ⟨![[(0, 1), (2, 8), (5, 4), (6, 0), (8, 7)], [(0, 8), (1, 0), (6, 6), (7, 5), (8, 1)], [(2, 0), (3, 8), (5, 2), (7, 4), (8, 6)], [(1, 6), (3, 2), (5, 1), (6, 4), (7, 0)]], ![[[5], [68], [68, 258]], [[66], [257]], [[136]], [[10], [136], [68, 136]]]⟩
def k18 : Cache := ![(recBits% 11 0xd0da1742a84507a0cb5169ad25a2ab155aaa552aa0b616a2d25a0ac15629c530a594a29251ca30f41e63c4780b816e2d0570ad1542a4540a60f81ec3c8780d019c330640bc1742e05b0b41642b8560800fc1f03c06c0d41a0330600bc170210400780e81c),(recBits% 11 0xd0da1942a83d065a4b45682ac552aa0b616b2d25a0ab9552a8538a51492905187a0f21e23c05c0b716c2d45a0ae15a2b0548a814c1f03d87a0f21e0340670ca1902f05d0b81682c8580ae1001f03d0780d41a0320620c01782e0440841001e03a0700d81a),(recBits% 11 0x343285d0aa1141e835055a8b4968ad0554aa0b616b2d45a0ac1572ac554a714d29852ca5149290518a28f41e63c4780b816e2d4570ad1542a0530a50f81e83c0670cc1942f05d0b61682c8580ae1582003f07c0d81a8340640c41802f05a0881082003e0740d81a),(recBits% 11 0x343a8650ba1342283d06a0ab4d68ad0556aa8b616a2d0560aa95429c530a594928e5147a0f31e23c05c0b716a2d0570ad1562a4540a60f81e83c0680ce1983285e0ba1702c0570ac1542003f07c0f01b0350620c01782d0440841001f03a06c0d019)]
theorem table18 : correct roots z18.1 d18 k18 = true := by decide +kernel
theorem single18 : fast roots z18.1 z18.2 d18 k18 1 = true := by decide +kernel
def q18 := quick z18.1 z18.2 d18 k18 2
theorem step18_0 : (pairRows.take 40).all q18 = true := by decide +kernel
theorem step18_1 : ((pairRows.drop 40).take 40).all q18 = true := by decide +kernel
theorem step18_2 : ((pairRows.drop 40).drop 40).all q18 = true := by decide +kernel
theorem double18 : fast roots z18.1 z18.2 d18 k18 2 = true := by
  change pairRows.all q18 = true
  apply joinRows 40 step18_0
  apply joinRows 40 step18_1
  exact step18_2

theorem tray18 : OddFour.Cells.check roots z18.1 z18.2 d18 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table18 single18 double18
theorem pass18 : certifyFull roots z18.1 z18.2 d18 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray18,by decide +kernel⟩
theorem ready18 : readyFull (base roots) (OddTwo.Small.colour z18.1) z18.2 := wordFull lab tri pass18
def z19 : ℕ × Shade := ((recBits% 11 0x7085419452865040981101a023817009090720d2444488810820e30c4888a110188300520a2118228440660a4128240340640c016), 2)
def d19 : Data := ⟨![[(0, 1), (2, 3), (5, 6), (6, 7), (8, 0)], [(2, 0), (3, 1), (6, 6), (7, 7), (8, 8)], [(1, 4), (3, 6), (4, 3), (5, 1), (7, 8)], [(1, 8), (5, 4), (6, 0), (7, 5), (8, 6)]], ![[[33], [6, 33], [33, 68]], [[12], [136], [65, 136]], [[48], [144], [48, 72]], [[34]]]⟩
def k19 : Cache := ![(recBits% 11 0x686d0ca1542283d065a8b4d692d15a0aad552a95505b0b51692d0560ab15429c530a594928e5187a0f31e23c05c0b71682b8568ab1542a05307c0f61e83c8780d019c3205d0b816c2d0590ae1582003f07c0f01b0350680cc190310600bc1102003c0740e01b),(recBits% 11 0x34368650ba1542283d06a0ab51692d15a0ab15516c2d65a0ac1572aa538a694a290518a28f31e43c4780b816e2d85a8ae15a2b0558aa1522a0538a60f81ec3d0780d019c3285e0ba1702d8590ae1582a83f07c0d81a8340640c41802f05a0881001f03a0700d81a),(recBits% 11 0x343a86d0ba1342283d06a0ab4d68aab554aa0b616b2d4560ab9562aa550a714c296520a394628a3c4780b816c2d45a0ae1582ac548a714c2943e07b0f01a0338640bc1742d8590b01582a83f07c0f01b0350680c41802d0440841001f03a0700d81a),(recBits% 11 0xd0da1942e83d06a0ab51692d0558aa55416c2d65a0ac1552a8538a694b292520a30f41e63c85c0b716c2d0570ac1522a05287c0f41e43c0670cc1943205e0ba16c2c8580ae1582a84007e0f81e83606a0d0198310600bc1702d0440841001f03a0700d819)]
theorem table19 : correct roots z19.1 d19 k19 = true := by decide +kernel
theorem single19 : fast roots z19.1 z19.2 d19 k19 1 = true := by decide +kernel
def q19 := quick z19.1 z19.2 d19 k19 2
theorem step19_0 : (pairRows.take 40).all q19 = true := by decide +kernel
theorem step19_1 : ((pairRows.drop 40).take 40).all q19 = true := by decide +kernel
theorem step19_2 : ((pairRows.drop 40).drop 40).all q19 = true := by decide +kernel
theorem double19 : fast roots z19.1 z19.2 d19 k19 2 = true := by
  change pairRows.all q19 = true
  apply joinRows 40 step19_0
  apply joinRows 40 step19_1
  exact step19_2

theorem tray19 : OddFour.Cells.check roots z19.1 z19.2 d19 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table19 single19 double19
theorem pass19 : certifyFull roots z19.1 z19.2 d19 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray19,by decide +kernel⟩
theorem ready19 : readyFull (base roots) (OddTwo.Small.colour z19.1) z19.2 := wordFull lab tri pass19
def batch : Palette := [z16, z17, z18, z19]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready16
  · exact ready17
  · exact ready18
  · exact ready19
end EFL13M33Three.QuadNine.OddFive.Cells.Y10.B16
