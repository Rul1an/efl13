module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B0
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z0 : ℕ × Shade := ((recBits% 11 0x741681a8550218c3080d0160230944084d0320430048c8910520830849091120224440870c4184300520a212c2202a0500940c00e), 0)
def d0_0 : Data := ⟨![[(3, 4), (8, 1), (7, 7), (5, 2), (1, 6)], [(6, 7), (4, 2), (7, 4), (8, 8), (0, 6)], [(8, 2), (6, 6), (2, 5), (7, 3), (1, 7)], [(4, 3), (8, 4), (5, 5), (3, 6), (2, 2)]], ![[[136], [34, 136]], [[257], [48, 257]], [], [[20], [48], [9, 48]]]⟩
def k0_0 : Cache := ![(recBits% 11 0x1a1b43285509a114156a2d35a2b41562ab530a5d4aa94512a21432853c8788f016c2d65a8b49582ae558aa94929051ca31451e83c8788cc1943245c0b51682b0558aa15229c530a50f81ec3c8670cc1943205d0b816c2d0590b015c2a8350680cc1882f05c0841001e03a0700d81a03204808810),(recBits% 11 0x1a1d43285d0aa0f4196a2d35a0ab155aa9550a614aa94510a19429e43c6788f096c2d45a4ac1572aa520a39461e83cc780cc196328648c81702dc5b0b515c2b4560ab15429c530a50f81ec3d0670cc1902f05c0b41602b85506c0d41a0330640c01782d0440841001f03c0700d81a0320480800f),(recBits% 11 0xd0da1942e84507a0cb51692d15a0ab1552a9550a614aa94512a19429e43c6788f016c2d65a8b41582ae550a494728a3d0798f21e23c0660cb194324640b716a2d0560ab1542a4540a714c2943d87a0f21e0340670c81742e05b0b41642c0570ac1541a8330640c41802f05c0840f81e03a0700d0190240440800f),(recBits% 11 0xd0ea1b43285509a1141e82ad45a6b4968aac554aa55429752ca554a289510a19429e43c6784f016c2d45a4b41572ac550a494828e5187a0f3198324640b716a2d0570ad1562a4540a614a1f03d0790cc1942f05d0b816c2c8580ae1581b0330640bc1702d0420800f81e03806c0d0190260480880f)]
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
def z1 : ℕ × Shade := ((recBits% 11 0xe82d03a0219c0a808c2520a40444885081802444488810520830c508a012422844886108180290510a01282404604a0640c01602a0380680c), 1)
def d1_0 : Data := ⟨![[(3, 7), (6, 8), (8, 2), (5, 0), (4, 6)], [(4, 2), (6, 7), (7, 5), (1, 8), (8, 6)], [(8, 5), (6, 6), (5, 2), (7, 8), (2, 0)], [(8, 3), (7, 4), (3, 5), (2, 2), (0, 8)]], ![[[48], [9, 48]], [[18]], [[68], [48, 68]], [[9], [9, 144], [9, 258]]]⟩
def k1_0 : Cache := ![(recBits% 11 0x343a86d0ba1542684506a0ab4d692d15a0aad552a9530a5d4b295528a2543a8650a790f11e02d85acb51582ae558aa14929051ca28f21e0330650c91702d85a8b41582ac550a914e2985287b0f41e4338660ca1742e05b0b41602b8560aa0d81a0330620c0170220420800f81e03806c0d01902604808810),(recBits% 11 0x1a1942e85508a0f41a82ad45a6b4555aa9550a614ba95528a254428650a790f19e23c05b0b596a2d0560ab954292520a39451e83c8788cc196328648c81702dc5b0b51682b0558aa1522a0530a50f81ec3d0790d019c3305e0b61642c0570ac0d81a0330640c41802f05c0881001f03c0700d81a03204c0880f),(recBits% 11 0x1a1d4368650ba1342283d065a8b4968ad0558aa95429652aa5143a8650a790f19e02d85acb51682ae558a494828e5147a0f11e0330658c91902dc5a8b415c2b4550a91502983e07b0f41e43c0670cc1943205e0ba1702d8590b015c2b05506a0d0198320620c01702d0420800f81e03806c0c8130240440800f),(recBits% 11 0xd0ea1b43284507a0cb5169ad2558aad5429852ca514428750a790f19e23c2780b616b2d0560aa95429051ca30f31e43c4780cc1963245c0b61682b8568ac1562a8540a614a1f03d8790f01a0330650c81782e85b0b41602b85506c0d41983205c0b41102003e06c0d0190240440800f)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x1d0750aa0c09808c29842224428810920640a60490920226308500921202284488610a210308520a2140240450880ac130240320600a80e), 2)
def d2_0 : Data := ⟨![[(4, 5), (2, 1), (7, 3), (8, 4), (6, 7)], [(1, 0), (8, 7), (5, 3), (3, 6), (6, 4)], [(8, 3), (6, 1), (3, 4), (2, 6), (4, 8)], [(0, 8), (5, 0), (7, 1), (8, 5), (1, 7)]], ![[[20], [132]], [[34], [72]], [[68], [72], [20, 72]], [[33], [257], [34, 257]]]⟩
def k2_0 : Cache := ![(recBits% 11 0x1a1d43285d0aa1341e82ad45a6b4555aa9550a614a289510a19429e33c4784f016b2d25a0ab9562a8520a394628a3d0790f119832c650c81702dc5b0ae15a2b0558aa15029c530a50f81ec3d0790ce1982f05d0b81642c05606c0d41a0330640c41802f05c0881081e03a0700d8190260440800f),(recBits% 11 0x343a86d0ca1342283d055a8b4d692d1558aa95429752ca554a28950ea19429e33c2780b49682ae558aa95429051ca30f31e23c0660c91902e05b8b51682b8558a91502943e07a0f21e0340670cc1902f05d0b816c2c8580ac1541b0340660c41782e05a0881081f03a0700d81a03204808810),(recBits% 11 0x343a86d0ca17426845075a6b4968ad0558aad54aa8530a554a28950ea19429e43c6788f016c2d6558aa14929051ca28f31e23c0660cb1902e05b0b51682b8560ab1542a4540a714c2943d8790f0198328640ba1702d0580ae1581a8330640c41802e05a0881001f03a06c0d0190260480800f),(recBits% 11 0x68650ba15426832d45a6b4155aa9550a614ba95528a25442863c878cf11e02d85acb51692d0560ab9562aa524a41471e83cc790f019832c640b816c2d0568ac1542a05387c0f61e83c8780ce198328640ba16c2d0590b015c2b0350680cc1882f05c0841001f03c0740e01b03404808810)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x3a0ea143081502603405808c25212414808890921140a810c01212404488891020c414610c0122224440860c4184240450540a4140260480680c017), 6)
def d3_0 : Data := ⟨![[(3, 8), (8, 0), (1, 4), (6, 5), (4, 3)], [(3, 2), (2, 4), (8, 5), (7, 1), (4, 8)], [(0, 1), (6, 0), (8, 3), (1, 8), (7, 5)], [(8, 2), (5, 7), (6, 8), (2, 3), (7, 0)]], ![[[72], [3, 72]], [[136], [48, 136]], [[3], [129]], [[36], [68]]]⟩
def k3_0 : Cache := ![(recBits% 11 0x1a1d43685509a1141e82ad35a4b45682ac556aa54c29752ca554a28850ea19429e43c4784f016a2d2560ab1552a8524a394628a3c8788f019832c650b816e2d85a8b415a2ac550a91502985287b0f41e4338660c81742d85a0b015c2b05506c0d41983105e0b81101f03c0740e01b03404c0900f),(recBits% 11 0x68750da1742a84d08a0d415692d15a0ab15529852ca5144a8750ca14f21e23c2780b616b2d45a4ac1572ac550a494828e518a28f31e23c0660cb1943245c0b716c2b8568ac1562a8548a814e2943d87a0f219c330640b816c2d0580ae1581b0350680cc1883005c0881081e03806c0c8130240440800f),(recBits% 11 0x1a1d42e85509a1141969ad25a2b4155aaa552aa14ba9652aa51442863c878cf116c2d65a0ac1572ac550a494828e3cc790f11e0330658ca1902e05b8b616a2d0570ab1542a4540a714c1f03d87a0f21e0340670cc1902f05c0b61642c0570ac0d81a0330640c01782e04007c0f01d03606809811),(recBits% 11 0xd0ea1b43285d09a1141d69ad25a0aad552a9550a594aa9450ea19429e43c6780b61692d0560aa149290518a28f41e63c8780cb1943205c0b615c2b0550a915029c5287c0f61e83c8780cc1943205e0ba1702d85a0b21602b85606c0d41a0320620c01782e05a0881001f03c0740d0190240440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B0

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B4
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z4 : ℕ × Shade := ((recBits% 11 0x1a855061840981101585a4244488510211420810c0921240448600a212424045089110214420610941202382a0520981201902c0540a00e), 2)
def d4_0 : Data := ⟨![[(6, 7), (4, 3), (5, 6), (2, 8), (8, 5)], [(8, 8), (3, 0), (0, 6), (6, 1), (4, 7)], [(6, 5), (8, 4), (5, 8), (1, 1), (7, 6)], [(2, 6), (1, 0), (8, 7), (3, 8), (7, 5)]], ![[[36], [36, 72]], [[17], [65], [17, 72]], [], [[10], [136], [20, 136]]]⟩
def k4_0 : Cache := ![(recBits% 11 0x1a1b43285508a0f41a82ad45a6b49682ac556aa954a9852ca5144a8850ea19429e43c6784b616b2d4560ab155292520a39461e83cc780cc196324640b51682b8568ab1522a05287c0f61e83c0680cc1902e85c0b41642b85506c0d4198320600bc1702d0440800f81e03a06c0d0130240440800f),(recBits% 11 0xd0ea1b43285d09a1141969ad25a2b4155aaa550a614ba9652aa5144a8650a790f11e13c05b0b51682b0558aa954292514790f11e0330658ca1902e05b8b616a2d0568ac1562a8548a814c2943d87a0f019c330640ba1702d85a0b01581b0350640c41802d0440841001f03c0700d0190260480800f),(recBits% 11 0x343a8650aa1342283d055a6b49682ab554aa55429752ca554a28750ca14f21e33c25b0b596a2d2560ab956292520a39461e83c4780cc1963205c0b716a2b8558aa1522a0530a50f81ec3d0790f01a0338660ca1902f05c0b61642c0560aa0d0198320620c01782e0440800f81e03a0700d81a03204c0880f),(recBits% 11 0x68750da1542684506a0ab4d692d15a0aa55429752ca554428750ca14f21e33c4784f016c2d45a4b41582ae558aa94929051ca28f41e63c8788f0198328648c816e2d85a8ae15a2a8548a814e2985287c0f41e43c0680ce1982e85c0b41642b8560aa0d81a02f05c0b4110210400740e01a0260480880f)]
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
def z5 : ℕ × Shade := ((recBits% 11 0xe80a8550218c30814c2984b0848484908207306480829041422484508910c210310610a21242404608a110158260300580a80d), 0)
def d5_0 : Data := ⟨![[(6, 4), (8, 7), (1, 5), (7, 6), (0, 1)], [(4, 8), (7, 2), (5, 3), (3, 7), (8, 6)], [(6, 6), (2, 8), (3, 5), (8, 2), (5, 7)], [(6, 2), (8, 8), (2, 7), (7, 3), (4, 1)]], ![[[258], [5, 258], [129, 258]], [[24], [40]], [[40], [96], [5, 40]], [[20], [20, 129]]]⟩
def k5_0 : Cache := ![(recBits% 11 0x1a1d43684507a0ab51692d1558aa954aa8530a554a28750ca14f21e33c4784b596a2d2560ab9562aa520a39461e83cc790f11e0330658ca1923205c0b716c2d4570ab1542a0530a50f81e83c8780d019c330650c81782e85b0b41602b85506c0d4198320600bc1702103e0780d81a0320480800f),(recBits% 11 0x1a1b43285d0aa1141e835055a8b4d692ac554aa14c29752ca5144a8850e790f19e12d85a8b49682b055cab1552a8524a414628a3d0798f11983205c0b716a2d0568ab1542a4540a614a1e83c8680ce1982f05d0b61642b85606c0d01983105e0b8168220420800f81e03806c0d0190260480880f),(recBits% 11 0x1a1d43285d0aa1341e835055a8b4d692d15a0ab155aa9550a614ba94512a2143a853c6788b616b2d2560ab956292520a39461e63c8788f01923205b8b61682b4560ab1502985287c0f61e4340660c81782e85c0b61682c0570ac1541b0350640c41802e05a0881082003c0740e01b0260440800f),(recBits% 11 0x343a86d0ca1542684507a0ab4968ad0558aa954aa8530a554a28950ea14f21e33c45acb51692b055caa94928e518798f21e23c0660cb1943245c0b716a2d0570ad1582ac550a915029c530a50f61e83c8780ce1942e05b0b41602b05506c0d41a0320620c01782e05a0840f81e03a0700d01902604808810)]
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
def z6 : ℕ × Shade := ((recBits% 11 0x3a0ea0c328630c204c0880d01520a4044084503205408608c012224244488104184304508a0124228448880c6140250460880a8140260340640b80d), 3)
def d6_0 : Data := ⟨![[(4, 0), (7, 4), (1, 8), (8, 5), (3, 2)], [(8, 0), (7, 5), (4, 7), (5, 1), (6, 4)], [(8, 1), (5, 2), (2, 0), (6, 7), (7, 6)], [(6, 8), (8, 4), (2, 5), (3, 0), (1, 1)]], ![[[10], [18], [24]], [[96]], [[132], [65, 132]], [[10]]]⟩
def k6_0 : Cache := ![(recBits% 11 0xd0ea1742a84d07a0d4156a2d35a4aad552a852ea594a289510a1d429e43c4784f016b2d45a4b41582ae558aa954292520a394628a3d0798f21e232c650c91902e05b8b61682b8568ab1542a4540a714c1ec3c8680ce1983285e0ba1642b8560660c81802f05a0881081f03c0740e01a0320480800f),(recBits% 11 0x68750da1942e84d08a0f4196a2d35a0ab1552a8530a5d4b294512a21429e23c05acb51692d055cab1552a851ca31451e83c4780cc194324640b616a2d0570ab1542a4538a60f81ec3c8780d01943205d0b61682c8580aa0d81a8340640c01782e05a0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0x68750da1942e84507a0cb4d692d15a0aad552a952ea5143a8650a790f11e02d45a4b41582aa550a494728c3cc790f019832c650c81702dc5a0ae1582a8548a814a1f03d87a0f21e0340670ca1782e85c0b61682c8580ae1582a83606a0d0198320620c01782e05a0840f81e03a0700d0190260480880f),(recBits% 11 0x1a1b43285509a1141e82ad45a6b4968ad0554aa55429852ea554a289510a1d432853c878cf096c2d45a4ac1572aa520a39461e83cc790f11e0330650c91902e05b8b415a2b0558aa15229c530a50f81e83c8670ca1902e85c0b41642c0560aa0cc1903105e0b41081f03c0740e01a0240440800f)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x1d03a02a043286102a03b0b48284908a1040c60890911220418820c314428450090114220430850c41482884608a110150290480640680c), 4)
def d7_0 : Data := ⟨![[(1, 1), (4, 3), (3, 8), (8, 7), (7, 5)], [(6, 0), (5, 2), (3, 3), (1, 7), (8, 6)], [(7, 6), (5, 0), (4, 5), (8, 2), (6, 7)], [(2, 8), (6, 6), (7, 1), (0, 2), (8, 0)]], ![[], [[10], [40], [72]], [[144], [40, 144]], [[5], [257]]]⟩
def k7_0 : Cache := ![(recBits% 11 0xd0ea1942e84d06a0ab4d692d0556aa55429652aa514428750ca14f21e33c4784f016c2d65a4b41582ae558aa14828e518a28f41e63c0660c91902e05b8b616a2b4560ab1522a0538a614a1f03d8780d019c330640bc1742e0590ae1541b0350660c41802e0440841001f03a0700d81a03204c09011),(recBits% 11 0x68650ba1542283d06a0ab5169ad25a0ab155aa9530a594aa94512a2143a8650a790f19e22d85acac1572aa524a414728c3d0798f21e0330640b816e2d85a0ae1582a8540a714a1f03d8790f019c330650c81782e05b0b215c2b0550660c81883005c0b41102003c0740e01b03404c0800f),(recBits% 11 0x1a1d43285d0aa1341e835055a8b45562ab554a5d4b295512a2143a863c6788f016a2d25a0ab9562aa550a414628a3d0798f0196328640b816e2d85a0ae15a2a8548a814e1f03d8790f01a0338650bc1742d0580ac1541b0350680cc1883005e0b81682204007c0f01d03806c0c8130240440800f),(recBits% 11 0x34368650ba1541e832d45a2b4155aa9550a614ba95512a19429e43c6788f016c2d45a0ac1572ac524a39451e83cc790f119832c650c91902e05b8b515c2b4560ab1542a4538a50f81ec3d0790f01a0338660ba1702d85a0b215c2b05506c0d41a0320620b81682204007c0d81a0260440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B4

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B8
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z8 : ℕ × Shade := ((recBits% 11 0xe83a85502194318610218524044488108a1040a604c012224241050890114220430850c414c2504908c114220270320580680c), 0)
def d8_0 : Data := ⟨![[(5, 4), (4, 2), (0, 5), (6, 7), (8, 6)], [(1, 7), (7, 6), (8, 3), (2, 5), (6, 2)], [(8, 4), (5, 7), (3, 3), (1, 8), (2, 6)], [(8, 2), (6, 8), (3, 1), (7, 7), (4, 3)]], ![[[17], [33]], [[6], [132]], [], [[144]]]⟩
def k8_0 : Cache := ![(recBits% 11 0x34368650ba15422835055a8b4d692d0558aad54aa8530a5d4b295528a25442853c8788f096a2d25a0ac1562aa550a494628a3d0798f219832c650b816e2d85a8ae15a2ac540a60f81ec3d0680ce1983205d0b81682c85506c0d41a0330640c41802e05a0881082003c0740e01a0260480800f),(recBits% 11 0x68750da1742684506a0ab5169ad25a0ab1552a8530a514428750a78cf09e02d65a8b41562aa550a414728c5147a0f31e43c4780cb194324640b816c2d45a0ae1582ac548a814e2943e07b0f41e43c0680cc1943205e0ba1702c8580ae1581b0350680cc1883005e0b81682003e0740d81a03204c09010),(recBits% 11 0x343a8650ba1342283d065a8b4d692d15a0ab155aa9550a5d4aa94512a2143a8650a790f19e02d65a4b41572ac554aa14929051ca31451e83cc790f019832c640b716c2d0570ac1542a0538a50f81ec3c8660ca1902e05b0b41642c0570aa0d8198320620b81682003e0780e01b03404c0800f),(recBits% 11 0xd0ea1b42e84d08a0f41968ad0558aa55429652aa5144a8750c78cf11e02d85acb41582ae558aa149290514798f21e23c0660cb1922e05b8b51682b8568ac1562a8548a814e2985287b0f21e0338660c81742e05b0b415c2b05506c0d4198320620c0168220420800f81d03806c0d0190240440800f)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x3a0ea14328630c205409808c298424148088910a1124244c8290418228848890110218420600a4140230450880a4140270340580a80d), 2)
def d9_0 : Data := ⟨![[(3, 0), (6, 6), (5, 7), (8, 3), (4, 8)], [(8, 5), (7, 1), (6, 7), (2, 0), (5, 6)], [(7, 4), (2, 1), (1, 7), (3, 5), (8, 0)], [(1, 8), (0, 4), (4, 6), (6, 1), (7, 7)]], ![[[96], [96, 144]], [[96], [96, 257]], [[6]], [[17], [17, 34], [17, 68]]]⟩
def k9_0 : Cache := ![(recBits% 11 0x343a8650aa1341e835055a4b45682ac556aa94c29752ca554a289510a1d431e43c65b0b596a2ae558aa14928e514798f11e0330658c91702d45a0ae15a2ac550a91502985287b0f41e4338660ca1902e85c0b61602b05506c0d01983005e0b81102104007c0f01d03806c0c8130240440800f),(recBits% 11 0x686d0ca17426845075a8b4d692d0556aa95429852ca5144a8750a784f016c2d65a4b41582aa550a494828c514798f21e23c0658ca1923205b0b51682b4560aa15029c5307c0f61e83c0680cc1942f05c0b61682c8580ac1541b0350680cc190310600bc1702d0440800f81e0360680c8130240440800f),(recBits% 11 0xd0da1742a84507a0ab5169ad25a2ab1552a9530a5d4b28850ea18f19e23c2780b616a2d25a0ac1572ac550a494828e518a28f41e63c8788f0198328648b816e2d85a0ae15a2a8548a714c2943e07a0f01a0330640ba16c2d0590b01582a8360660c81882f05c0b41102103a0700d8190260480800f),(recBits% 11 0xd0ea1b42e84d07a0ab4d68ad0556aa55429752ca554a28850ea14f21e23c2780b616a2d25a0ac1562aa524a39451e83cc788f019832c650c81702dc5b0b51682b8560ab1522a0538a50f81e43c0680ce1943205e0ba16c2c05506c0d41a0330620c0178220420800e81c03204c09011)]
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
def z10 : ℕ × Shade := ((recBits% 11 0x740d42a830ce0540861488910a124228410218322444083105208308600a114024045089110218428620c21802885009211c140260480580680c), 0)
def d10_0 : Data := ⟨![[(8, 1), (3, 2), (2, 6), (7, 3), (4, 4)], [(5, 4), (7, 8), (8, 3), (6, 2), (4, 1)], [(6, 3), (7, 5), (0, 2), (8, 4), (1, 6)], [(8, 7), (6, 1), (1, 8), (3, 4), (2, 2)]], ![[[20], [136], [10, 20]], [[96], [20, 96]], [[3], [258], [65, 258]], [[10], [10, 132]]]⟩
def k10_0 : Cache := ![(recBits% 11 0x68750da1942e84d08a0f419692d15a0ab15429852aa5144a8750c790f19e23c2780b616b2d45a0ac1572aa550a494828e518a28f31e43c4780cc1943205c0b716a2b8568ac1562a8548a814c2943d87a0f01943205d0b81682c0570ac1541b0350680c41802f05a0881081f03c0700d0190260440800f),(recBits% 11 0x1a1d43685d0aa13422835055a6b49682ac556aa95429852ea594a28850ea14f21e22d85a8b49682b0558aa95429251ca31451e63c8788cc1963245b8b616a2b8568ac1562a4540a714c1ec3d0790f019c328640b816c2d0580ae1541a8340660c81883005e0b8168220420800f81e03a0700d81a0260480800f),(recBits% 11 0xd0ca15426835055a8b4d692d0556aa95429852ea594a289510a14f21e33c4784b616b2d45a4ac1572ac524a41461e83cc790f019832c650c91702dc5b0b51682b4560ab1542a0530a50f81ec3d0790f01a0338660ca1742d85a0b21602b05506a0d0198320620c01682104007c0f01d03406409010),(recBits% 11 0xd0ea1b42e84d08a0f4196a2d35a4b45682ac554aa55429752ca5544a8850ea14f21e33c05b0b51682ae558aa14929051c7a0f31e43c4780cc194324640b716c2d0570ad1562a4540a714c2943e07a0f219c330650c81742d85a0b21602b05506c0c81882f05c0b41081f03c06c0d0190260480800f)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x3a02a143186101585a42480889089823026009090620828850092122224430620c2140250490901142202804e0680c01602a0500700d), 0)
def d11_0 : Data := ⟨![[(7, 3), (4, 8), (8, 7), (2, 4), (6, 6)], [(5, 3), (7, 6), (8, 8), (3, 7), (1, 4)], [(8, 5), (6, 3), (0, 1), (5, 8), (7, 7)], [(8, 6), (6, 1), (4, 2), (2, 8), (1, 3)]], ![[], [[136]], [[65], [96], [96, 257]], [[20], [3, 20]]]⟩
def k11_0 : Cache := ![(recBits% 11 0x1a1d43685d0aa13422835055a8b4d692ac554aa54c29652aa254428750c78cf09e02d65a8b49682ac554aa14828e518a28f41e63c8780cc196328648c816c2d45a0ae15a2b0558aa15229c530a50f61e83c0680cc1902f05d0b41642c05706c0d41a0330640c41802f05a0881001f03c0740d0190240440800f),(recBits% 11 0x686d0ba1542684506a0ab5169ad25a0aa95429852ea594a289510a1d429e43c4784b616a2d25a0ac1572ac554aa14929051ca31451e83cc790f1198328648b816e2d8568ac1562a0538a60f81e83c0680ce198328640b816c2d0590b015c2b0340660c81882e05a0841001f03c0740d81a0320480880f),(recBits% 11 0xd0ea1b43285d09a1141969ad25a2aad552a9550a5d4b295528a21432853c4780b616b2d45a0ac1572ac550a49481e83c8788f0198328648b816c2d45a0ae1582ac550a914c2943e07b0f41e43c0680ce1943205d0b816c2d0590b01541b0350660c81882e05a0881082003e0700d0190260480800f),(recBits% 11 0xd0da1942e84d08a0cb5169ad15a0ab155aaa552aa14c295528a254428750ca14f21e33c4780b616b2d0560ab154292520a39451e83cc788f019832c650c91902e05b0b515a2ac550a915029c530a50f81ec3c8680c81742d85a0b01582a8350680c81882f05c0b41001f03c0740d81a03204808810)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B8

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B12
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z12 : ℕ × Shade := ((recBits% 11 0x740c328610260440761690111221422840c11813004808890620a304600a2126228448840c21482884a08c1142202a0520a0128240300580700c), 1)
def d12_0 : Data := ⟨![[(1, 0), (7, 5), (6, 4), (2, 7), (3, 8)], [(4, 5), (6, 3), (7, 4), (5, 0), (8, 7)], [(6, 5), (3, 0), (1, 2), (8, 4), (4, 8)], [(7, 7), (5, 5), (0, 2), (2, 0), (8, 6)]], ![[[10]], [[48], [96], [18, 96]], [[18], [24]], [[129], [34, 129]]]⟩
def k12_0 : Cache := ![(recBits% 11 0x1a1d4368650ba1141e835055a8b4d692d0556aa95429852ca5144a8850e790f09e02d65a4b41582aa550a494828c5147a0f31e43c4780cb1923205b0b51682b8568ac1562a4540a714c2943d87a0f21e0340660ca1902f05d0b61642b8560aa0d01983005e0b81682204007c0e81a03204c09011),(recBits% 11 0x686d0ca1542283d06a0ab5169ad1558aad54aa8530a5d4a28950ca14f11e02d85acb51682b055cab154292520a39451e83c8660c91902e05b0b51682b8560ab1542a4538a614a1f03d87a0f21a0338660ca1782e85b0b015c2b0350680cc190310600bc168220420800f81e03a0700d01902604808810),(recBits% 11 0x343a85d0aa0f41a82ad35a4b45682ac556aa95429852ea594aa94512a2143a853c878cf11e12d85acb51582ae554a494828e518798f21e23c0660ca1902dc5b0b51682b8568ab1542a4540a714c2943d8780ce198328640b61682c0570ac1541b0350640c41802f05a0881081f03c0740d81a03204c09010),(recBits% 11 0x34368650ba15422835055a8b4d692d1556aa954a9852ca5544a863c878cf116c2d65a8b49682b0554aa14828c5147a0f31e43c0660cb1943205c0b61682b4560aa1522a05287c0f61e43c0660ca1902f05d0b816c2d0590b01581b0350680cc1883005c0b41102003e0780e81a03204c0900f)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x1d05a02a1541a810c61840a813011852404448850921142081502182302480898c3122220430620921202282904c0941201a0300580a80f), 1)
def d13_0 : Data := ⟨![[(6, 2), (4, 5), (8, 0), (7, 8), (1, 7)], [(2, 4), (8, 8), (0, 5), (7, 0), (4, 6)], [(8, 2), (6, 5), (5, 3), (1, 0), (3, 8)], [(3, 5), (6, 3), (8, 4), (5, 7), (7, 2)]], ![[], [[5], [20], [3, 20]], [[10], [40], [10, 96]], []]⟩
def k13_0 : Cache := ![(recBits% 11 0x686d0ba1542684506a0ab51692d0558aa954aa852ca554a28950ea19429e43c6788f096c2d65a8b49582ac554a494828c3d0790f019832c648c81702dc5b0b515a2b0558aa1522a0538a614a1f03d87a0f01a0338640ba1702d0590b015c1a8340660c01782e05a0841001e03a0700d81a0320440800f),(recBits% 11 0xd0da1942a84d08a0ab4968ad0554aa55429852ca5544a8650a78cf11e13c05b0b596a2d25a0ac1572ac524a31451e63c8780cc194324640b816e2d85a8ae15a2b0558aa1522a05307b0f41e4330650ba1702d85a0b01582a83606a0d0198320620c01702d0440840f81c03404c0900f),(recBits% 11 0x1a1d43285d09a1141e832d45a6b4968ad0556aa954aa8530a5d4b295528a254428650a790f19e02d65a8b41572ac550a494728a3cc788f01923205c0b716a2b8558aa1522a0530a50f61e83c8780d0198328640bc16c2d0590b015c2b0340660c01782e05a0881001e03a0700d81a0320440800f),(recBits% 11 0x1a1d43685d0aa13422835055a6b4968ad0556aa954a9652aa514428750a790f11e02d85acb51582ae558aa14929051ca28f41e43c4780cc1943245b0b51682b8560ab1542a4530a50f81ec3c8680ce198328640bc1742e05a0b015c2b05506a0d01983105e0b81102104007c0e81c0360680c8130240440800f)]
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
def z14 : ℕ × Shade := ((recBits% 11 0xe828650c61840981101184a4148088103205408604c0122242440838c31422484808a112220310600a2120230450560941201a0320580700c), 1)
def d14_0 : Data := ⟨![[(4, 4), (8, 6), (6, 5), (7, 8), (2, 3)], [(7, 5), (3, 0), (6, 4), (8, 2), (5, 6)], [(1, 4), (4, 7), (2, 8), (8, 5), (7, 6)], [(8, 8), (0, 2), (3, 4), (1, 0), (6, 7)]], ![[[144], [72, 144]], [[40], [72]], [[6], [6, 24]], [[10], [65], [10, 129]]]⟩
def k14_0 : Cache := ![(recBits% 11 0x1a1b43285509a1141e82ad25a2ab1552a9550a594aa94512a1d432853c6784f016c2d65a0ab9552a8524a31451e83c8788cc196328648c816e2d45a0ae15a2b0558aa1522a0538a614a1f03d8790ce1983285e0ba1702d8590b015c1b0340660c81802f05c0b41082003c0700d81a0260480800f),(recBits% 11 0x343a8650ba1542683d06a0ab5169ad25a2ab155aaa530a5d4b289510a1d431e33c2780b59682b055caa954292520a31451e63c8788f01943205b8b616a2b4560ab1542a0538a50f81ec3d0680cc1943205e0ba1702d85a0b015c2b05506c0d41a0320620c01782d0420800f81e03a0700d01902604808810),(recBits% 11 0x1a1d43285d09a0f41a82ad35a4b4155aaa552aa14ba95528a2143a853c878cf11e13c05acb51692d0560ab9552a8524a414628a3d0798f019832c650c91902e05a8b415c2b4560a915029c530a50f81e83c0680ce1902f05d0b81602b85506c0d4198310600bc1702d04207c0e81c03404c08810),(recBits% 11 0x1a1d43285d09a1141d6a2d35a4b45682ac556aa55429852ca554a28850ea14f19e23c2780b59692d055cab1552a8520a38f41e63c8788cc1963205c0b716c2d45a0ac1562a8548a714a1f03d8790f01a0338660c81782e05b0b41642c0570aa0d8198310600b41102003e0780e81c03204c0880f)]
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
def z15 : ℕ × Shade := ((recBits% 11 0xe818650c20540461690911221440815021823026009111020a30c50092122228440860c2180290510a0120230450540a40c81802e0380680c), 1)
def d15_0 : Data := ⟨![[(5, 3), (8, 8), (7, 5), (2, 4), (4, 2)], [(1, 0), (6, 5), (3, 2), (8, 3), (7, 6)], [(8, 7), (1, 2), (6, 6), (4, 5), (5, 0)], [(0, 5), (3, 8), (6, 3), (8, 6), (2, 2)]], ![[[48], [144], [48, 132]], [[10]], [[34], [96]], [[5], [65], [10, 65]]]⟩
def k15_0 : Cache := ![(recBits% 11 0xd0ea1942a84d08a0f41568ad0558aad54aa8530a554a289510a18f21e33c4784b616a2d25a0ac1562aa550a414728c514798f219832c650c91702d85a8ae15a2ac548a714c1ec3d0790cc1943205d0b816c2d0580ae1582a83606a0d0198320620c01782e05a0881001f03a06c0c8130240440800f),(recBits% 11 0x1a1d43285d09a0f41a82ad35a4b45682ab552aa14ba9652aa1d432853c878cf11e02d85acb41582ae558aa1492905147a0f31e43c4780cc196324640b716c2d45a0ae15a2b0548a814e2985287c0f21e0340670cc1943205e0ba1702d8580ae1582a8350660c41802e0440800f81d03806c0d01902604808810),(recBits% 11 0xd0ea1b43284d08a0f4196a2d25a2b41562ab554aa54ba9652aa5144a8850ea19429e33c25b0b59692d0560ab9552a8524a41451e43c4780cb194324640b716a2d0560aa15029c530a50f81e83c8780d01983285e0b81682c8560aa0d81a8320600bc1702d0440841001e03a0700d81a03204c09011),(recBits% 11 0x1a1d43285d0aa1341e832d45a6b4968ad0558aad552a852ea594aa94512a21431e43c6784f016c2d65a0ab9552a8520a30f41e63c8780cc196328640b616a2d0570ad1582ac548a814e2983e07b0f019c330650c81782e85c0b61682c8570ac0d81a0320620c01782103e0780e01b02604808810)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B12
