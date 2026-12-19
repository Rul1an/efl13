module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y10.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0xd419452865040a80ee0921240442881061232244408510920a4106189010c210310610a2140250490901181882a05006c0b015), 0)
def d20 : Data := ⟨![[(2, 4), (3, 1), (6, 7), (7, 6), (8, 5)], [(1, 2), (2, 7), (5, 3), (7, 8), (8, 1)], [(0, 2), (1, 3), (6, 1), (7, 7), (8, 6)], [(0, 7), (3, 4), (4, 1), (5, 2), (8, 3)]], ![[[68], [24, 68], [68, 136]], [[6], [36]], [[65], [66]], [[17]]]⟩
def k20 : Cache := ![(recBits% 11 0x686d0ca1742283d06a0ab4968ad0558aa95416c2d65a0ab95529c52ca5149290518a28f41e63c8788f01702dc5b0ae15a2b0558aa15029c530a50f81e83c0680ce1983285e0ba16c2d0590b015c2b04007e0f81a8340640c41802f05a0881082003e0740d81a),(recBits% 11 0x34368650ba0f41a82ad45a4b45682ac552aa0b616a2d25a0ac1572ac550a714d29852ca494828c5147a0f11e02dc5a0ae15a2ac548a814c2943e07b0f41e43c0680ce1902f05d0b81642c0570ac1542003f07c0d81a8340660c41802f05c0b41102003a0700d819),(recBits% 11 0x1a1b43285508a0f4196a2d25a2b41562aa5505b0b59692d0560ab9552a8534a51492903d0798f21e23c05c0b716a2d0570ad1582a8548a814e2983d87a0f21e0340670cc1902f05c0b41642c0570ac1001f83e07a0d81a8340640c41802f05c0881082003c0700d81a),(recBits% 11 0xd0da1942a84507a0cb5169ad15a0aad552a82d85acb51682b055cab1552a8538a694c296528a414728c3d0788f01702d45a0ae1582ac550a914e2983e07b0f019c328640bc1742d8590b01001f03c06c0d41a0320620c0178220420800f81e03a0700d81a)]
theorem table20 : correct roots z20.1 d20 k20 = true := by decide +kernel
theorem single20 : fast roots z20.1 z20.2 d20 k20 1 = true := by decide +kernel
def q20 := quick z20.1 z20.2 d20 k20 2
theorem step20_0 : (pairRows.take 40).all q20 = true := by decide +kernel
theorem step20_1 : ((pairRows.drop 40).take 40).all q20 = true := by decide +kernel
theorem step20_2 : ((pairRows.drop 40).drop 40).all q20 = true := by decide +kernel
theorem double20 : fast roots z20.1 z20.2 d20 k20 2 = true := by
  change pairRows.all q20 = true
  apply joinRows 40 step20_0
  apply joinRows 40 step20_1
  exact step20_2

theorem tray20 : OddFour.Cells.check roots z20.1 z20.2 d20 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table20 single20 double20
theorem pass20 : certifyFull roots z20.1 z20.2 d20 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray20,by decide +kernel⟩
theorem ready20 : readyFull (base roots) (OddTwo.Small.colour z20.1) z20.2 := wordFull lab tri pass20
def z21 : ℕ × Shade := ((recBits% 11 0xe11a8550205405808e05c024044483906a0c24644888910214424830c21242404408610a188308510a0124238300540a01281b), 2)
def d21 : Data := ⟨![[(1, 3), (3, 7), (6, 1), (7, 0), (8, 8)], [(0, 5), (2, 4), (4, 0), (7, 6), (8, 7)], [(0, 1), (5, 8), (6, 0), (7, 5), (8, 6)], [(1, 0), (2, 6), (3, 3), (5, 7), (7, 8)]], ![[[72]], [[5]], [[33]], [[6]]]⟩
def k21 : Cache := ![(recBits% 11 0x34368650ba1141e832d45a2b41562aa5505acb41582ae550a714d296524a414628a3d0798f21e23c05c0b716c2d45a0ae15a2ac548a814e2985287c0f61e83c0680ce1983285e0ba1702d8580ae1582a84007e0f01b0350680c41802f05a0841001f03a06c0d019),(recBits% 11 0x1a1b43285508a0f4196a2d15a0ab1552a82d85acb51692d055cab15429c530a594a292520a38f41e63c05c0b716c2b8568ac1562a8548a714c1f03c8780d019c3205e0ba16c2d0590b01582003f07c0f01b0350680cc1883005e0b8110210400780e81c),(recBits% 11 0x34368650ba1542283d065a8b4968aac554aa55416c2d65a0ac1572aa550a694b294524a41461e83cc790f01702d85a0ae15a2b0540a70f61e83c8780d019c330650c81782e85c0b61682c8580ae1001f83e07a0d81a0330640c41802f05c0881082003c0740e01a),(recBits% 11 0x343a86d0ca1742684506a0ab4d692d15a0aad54aa82d65a4b41582ac550a714d298524a414728c5147a0f21e23c05c0b61682b8560ab15229c5287c0f61e0340670c81782e85c0b61602b8560aa1001f83c06c0d4198310600b8168210400740e01b)]
theorem table21 : correct roots z21.1 d21 k21 = true := by decide +kernel
theorem single21 : fast roots z21.1 z21.2 d21 k21 1 = true := by decide +kernel
def q21 := quick z21.1 z21.2 d21 k21 2
theorem step21_0 : (pairRows.take 40).all q21 = true := by decide +kernel
theorem step21_1 : ((pairRows.drop 40).take 40).all q21 = true := by decide +kernel
theorem step21_2 : ((pairRows.drop 40).drop 40).all q21 = true := by decide +kernel
theorem double21 : fast roots z21.1 z21.2 d21 k21 2 = true := by
  change pairRows.all q21 = true
  apply joinRows 40 step21_0
  apply joinRows 40 step21_1
  exact step21_2

theorem tray21 : OddFour.Cells.check roots z21.1 z21.2 d21 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table21 single21 double21
theorem pass21 : certifyFull roots z21.1 z21.2 d21 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray21,by decide +kernel⟩
theorem ready21 : readyFull (base roots) (OddTwo.Small.colour z21.1) z21.2 := wordFull lab tri pass21
def z22 : ℕ × Shade := ((recBits% 11 0x3506a04a29410220340570490d1020d24448490111214420820c01242444808b10a210310610a41402504608a110198290500680c816), 4)
def d22 : Data := ⟨![[(2, 3), (3, 2), (4, 0), (7, 6), (8, 7)], [(2, 1), (5, 2), (6, 0), (7, 7), (8, 8)], [(1, 7), (5, 6), (6, 8), (7, 5), (8, 2)], [(0, 5), (4, 2), (5, 0), (6, 6), (7, 3)]], ![[[24], [24, 36]], [[36], [68], [68, 144]], [[34], [66], [66, 257]], [[33], [24, 33], [33, 68]]]⟩
def k22 : Cache := ![(recBits% 11 0xd0da1942e85507a0d4156a2d15a0ab1552a82d65a8b41582ae558a714d29852ca514929051ca31451e83cc788f016e2d85a8ae15a2b0558aa1522a0538a60f81e0340670ca1782e85b0b41602b0550800fc1f03606a0d01883005a0881001f03a0700d81a),(recBits% 11 0x34368650ba1141e835055a4b45682ac554aa4b61692d0560ab94e29a52ca51492905187a0f31e42e05b0ad1582a8548a814e2943e07b0f41e43c0680ce1983285e0ba1702d85a0b215c2b05507e0f81e83606a0d0198320620c01702d0440841001f03a0700d81a),(recBits% 11 0x34368650ba1141e82ad45a2b41562aa552aa0b616b2d255caa95429c52ca494828c5147a0f31e43c05c0b716c2b8568a915029c5287c0f61e83c0680cc1943205e0ba1702d8590b015c2b04007e0f41e03606a0d0198310600bc1702d0440841001d03806c0d019),(recBits% 11 0x68750da1942e85509a0f41969ad25a0aad552a95505b0b51692d0560ab15429c530a594928e5187a0f31e02e05b8b51682b8568ab1542a05307c0f41e0340670cc1782e85c0b41642c0570800fc1f03d0780d41a0330640c41802e0440800f81e03a0700d81a)]
theorem table22 : correct roots z22.1 d22 k22 = true := by decide +kernel
theorem single22 : fast roots z22.1 z22.2 d22 k22 1 = true := by decide +kernel
def q22 := quick z22.1 z22.2 d22 k22 2
theorem step22_0 : (pairRows.take 40).all q22 = true := by decide +kernel
theorem step22_1 : ((pairRows.drop 40).take 40).all q22 = true := by decide +kernel
theorem step22_2 : ((pairRows.drop 40).drop 40).all q22 = true := by decide +kernel
theorem double22 : fast roots z22.1 z22.2 d22 k22 2 = true := by
  change pairRows.all q22 = true
  apply joinRows 40 step22_0
  apply joinRows 40 step22_1
  exact step22_2

theorem tray22 : OddFour.Cells.check roots z22.1 z22.2 d22 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table22 single22 double22
theorem pass22 : certifyFull roots z22.1 z22.2 d22 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray22,by decide +kernel⟩
theorem ready22 : readyFull (base roots) (OddTwo.Small.colour z22.1) z22.2 := wordFull lab tri pass22
def batch : Palette := [z20, z21, z22]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ready20
  · exact ready21
  · exact ready22
end EFL13M33Three.QuadNine.OddFive.Cells.Y10.B20
