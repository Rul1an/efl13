module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y8.B32
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [84, 168, 304, 321, 386]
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

def z32 : ℕ × Shade := ((recBits% 11 0xe0ac13416614c084508610410604c05802a348290108a06408608911212102484889010c2143104908e0c8180290500900d0150280380680c), 6)
def d32 : Data := ⟨![[(0, 4), (1, 8), (3, 2), (6, 3), (8, 0)], [(0, 0), (4, 7), (5, 1), (6, 8), (8, 3)], [(1, 5), (3, 0), (5, 2), (7, 1), (8, 8)], [(2, 8), (4, 1), (5, 3), (6, 5), (7, 0)]], ![[[10]], [[17], [17, 260]], [[34], [34, 260]], [[144], [12, 144]]]⟩
def k32 : Cache := ![(recBits% 11 0x34ae94d28a2f45a8ad14788f09e0bc05a8b4968ad0530a5d4aa94512a2143a863c8788f096c2d25a0a714c2942e05b8b616a2d0568ac1542a4540a714c1f03d8790bc1742d0590b015c2003f07a0f01b0320620c0170220420800e81b03404c09011),(recBits% 11 0xd2ba554a28bd15a28f11e13c05a6b496829852ea594aa94512a2143a863c8784f016c2d45a4b414e2965285c0b71682b8568ab1522a05307c0f61e83c05e0ba1702d0590ae1001f83e07a0f01a8340660c81883005c0881082003e0780e01b03404c09011),(recBits% 11 0x695d2aa5145a8ad14788f09e0bc05a8b4968ad0530a554a28950ea18f21e33c2780b616b2d45a0a714c2962e05b8b51682b8568a91502985287c0f61e83c05e0ba16c2c0570ac1542003f07c0d81a8340620bc168220420800f81d03806c0d01902604808810),(recBits% 11 0xd2ca574aa94d28a3145e8b3c2782f0169ad052ea594aa8750ca14f21e13c05b0b51692d0538a614a1702dc5a8ad1562a8548a814c2943e07b0f41e02f05d0b81682c8580ae1001f03d06c0d4198320620c01782d0440841001f03a0700d0130240440800f)]
theorem table32 : correct roots z32.1 d32 k32 = true := by decide +kernel
theorem single32 : fast roots z32.1 z32.2 d32 k32 1 = true := by decide +kernel
def q32 := quick z32.1 z32.2 d32 k32 2
theorem step32_0 : (pairRows.take 40).all q32 = true := by decide +kernel
theorem step32_1 : ((pairRows.drop 40).take 40).all q32 = true := by decide +kernel
theorem step32_2 : ((pairRows.drop 40).drop 40).all q32 = true := by decide +kernel
theorem double32 : fast roots z32.1 z32.2 d32 k32 2 = true := by
  change pairRows.all q32 = true
  apply joinRows 40 step32_0
  apply joinRows 40 step32_1
  exact step32_2

theorem tray32 : OddFour.Cells.check roots z32.1 z32.2 d32 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table32 single32 double32
theorem pass32 : certifyFull roots z32.1 z32.2 d32 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray32,by decide +kernel⟩
theorem ready32 : readyFull (base roots) (OddTwo.Small.colour z32.1) z32.2 := wordFull lab tri pass32
def z33 : ℕ × Shade := ((recBits% 11 0x1c1582683cc1844c01512a15409052021340a608c09522a254091120124220430840c4184258310520a01201a0300540a00e), 8)
def d33 : Data := ⟨![[(0, 7), (1, 2), (4, 1), (6, 4), (8, 3)], [(1, 7), (2, 6), (4, 5), (5, 3), (8, 1)], [(0, 6), (3, 0), (6, 3), (7, 4), (8, 7)], [(2, 1), (4, 4), (5, 0), (6, 2), (8, 5)]], ![[[3], [3, 144]], [[6], [34], [24, 34]], [[264], [5, 264], [96, 264]], [[36], [260], [36, 72]]]⟩
def k33 : Cache := ![(recBits% 11 0x1a554a694517a2d4568a3c4782f0169ad15a0a614ba9652aa5144a8850e790f11e13c05b0b51692d0538a614a1702d85a8b415c2b4550a915029c5307c0f61e43c05e0ba1682c8580ac1001f83e0780d41a0320620c0170220420800f01c03606809811),(recBits% 11 0x1a574aa94d28a2f45a8a3c3784f05e02d45a2b414c29752ca5144a8850ea19429e43c4780b616b2d25a0a714d29852c5c0b61682b0558a914c2943e07b0f01782e85b0b21602b0550800fc1f03c06c0d01983005e0b8168220420740d81902604808810),(recBits% 11 0x1a554a28bd16a28f11e0bc05a8b456829852ca554a28950ea18f21e33c25b0b596829c534a50b816c2d45a0ae15a2b0558aa1522a0538a60f81ec3d05e0ba1702d85a0b21602b84007e0f81e03606a0c81883005e0881082003e0780e81c03404c08810),(recBits% 11 0x34ae95528a2f455e23c2782b5169ad25a0a614ba9652aa2543a8650a790f09e02d45a4b414e2965285c0b715c2b4558a814c2943e07b0f41e02f05d0b81682c8580aa1001f03d06c0d41a0330640c41802f05c0841001f03a0700d81a0260480880f)]
theorem table33 : correct roots z33.1 d33 k33 = true := by decide +kernel
theorem single33 : fast roots z33.1 z33.2 d33 k33 1 = true := by decide +kernel
def q33 := quick z33.1 z33.2 d33 k33 2
theorem step33_0 : (pairRows.take 40).all q33 = true := by decide +kernel
theorem step33_1 : ((pairRows.drop 40).take 40).all q33 = true := by decide +kernel
theorem step33_2 : ((pairRows.drop 40).drop 40).all q33 = true := by decide +kernel
theorem double33 : fast roots z33.1 z33.2 d33 k33 2 = true := by
  change pairRows.all q33 = true
  apply joinRows 40 step33_0
  apply joinRows 40 step33_1
  exact step33_2

theorem tray33 : OddFour.Cells.check roots z33.1 z33.2 d33 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table33 single33 double33
theorem pass33 : certifyFull roots z33.1 z33.2 d33 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray33,by decide +kernel⟩
theorem ready33 : readyFull (base roots) (OddTwo.Small.colour z33.1) z33.2 := wordFull lab tri pass33
def z34 : ℕ × Shade := ((recBits% 11 0x341e6142284308208c10604c0151a40424814c092021242049091120220430850c418425049090114220320600a41301a0320500700c), 7)
def d34 : Data := ⟨![[(3, 0), (4, 2), (5, 5), (7, 3), (8, 6)], [(1, 4), (2, 8), (4, 5), (6, 6), (8, 2)], [(2, 2), (3, 3), (4, 8), (5, 0), (6, 4)], [(0, 0), (1, 8), (5, 3), (7, 6), (8, 1)]], ![[[24], [24, 192]], [[6]], [[96], [17, 96], [24, 96]], [[33], [34], [34, 129]]]⟩
def k34 : Cache := ![(recBits% 11 0xd2ba554a68b515a28f11e0bc05a8b496829852ca554a28950ea14f21e33c05b0b596a2d2538a614b2942e05b8b51682b8568ab1542a0530a50f61e82f05d0b81682c8570aa1001f83d06c0d41a0310600bc1702104007c0f01d03806c0d0190260480800f),(recBits% 11 0x1a574aa94d28a2f45a8a3c4782f016a2d35a2b414c29752ca2143a8650a788f09e02d85a8b496829c530a58b816e2d85a0ae15a2b0558a914e2985287c0f21e02f05d0b61642c0560aa1001f83c06a0d0198310600bc170220400740e01b03204c09010),(recBits% 11 0xd2ca574aa94518a2f459e1bc2782f016a2d35a2b414ba9652aa254428750c788f096b2d45a0a694c2942e05b0b515c2b0558aa15229c530a50f81ec3c05e0ba16c2d0590b01542003f07c0d81a8340600bc168220420800f81d03806c0d0130240440800f),(recBits% 11 0xd2ba554a694517a2b451e23c2782f01692d15a0a614b295528a2543a863c878cf09e02d65a8b496829c534a50b816e2d45a0ad1542a45307c0f41e43c05e0ba1702d0590b01582003f07c0f41e03606a0d0190310600bc170220400780e01b03404c09011)]
theorem table34 : correct roots z34.1 d34 k34 = true := by decide +kernel
theorem single34 : fast roots z34.1 z34.2 d34 k34 1 = true := by decide +kernel
def q34 := quick z34.1 z34.2 d34 k34 2
theorem step34_0 : (pairRows.take 40).all q34 = true := by decide +kernel
theorem step34_1 : ((pairRows.drop 40).take 40).all q34 = true := by decide +kernel
theorem step34_2 : ((pairRows.drop 40).drop 40).all q34 = true := by decide +kernel
theorem double34 : fast roots z34.1 z34.2 d34 k34 2 = true := by
  change pairRows.all q34 = true
  apply joinRows 40 step34_0
  apply joinRows 40 step34_1
  exact step34_2

theorem tray34 : OddFour.Cells.check roots z34.1 z34.2 d34 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table34 single34 double34
theorem pass34 : certifyFull roots z34.1 z34.2 d34 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray34,by decide +kernel⟩
theorem ready34 : readyFull (base roots) (OddTwo.Small.colour z34.1) z34.2 := wordFull lab tri pass34
def z35 : ℕ × Shade := ((recBits% 11 0x341260cc084504a08301600a852021242284103204304600a910a2124204808b10c21431061094120238330520a0130250480680c80d), 0)
def d35 : Data := ⟨![[(0, 3), (3, 1), (5, 7), (6, 6), (8, 2)], [(0, 4), (1, 1), (2, 2), (6, 8), (8, 7)], [(1, 4), (3, 5), (6, 2), (7, 8), (8, 6)], [(2, 3), (4, 2), (5, 4), (7, 6), (8, 8)]], ![[[9], [33], [33, 264]], [[3], [66]], [[264], [192, 264]], []]⟩
def k35 : Cache := ![(recBits% 11 0x1a574aa94517a2d4568a3c4784f056a2d35a4b414c29752aa5144a8850ea18f21e13c05b0b516829c52ca50b816e2d0570ad1562a8548a60f81e83c05e0ba1702d85a0b21602b8560800fc1f03c06c0d41a0310600881001f03c0740e01b03404808810),(recBits% 11 0x34ae95529a2f4568a3c4784f05e02d45a6b496829752aa5144a8850ea18f21e23c2780b616a2d25a0a614a1702dc5a0ae1582a8548a814e2983e07b0f41e43c05e0ba1702d0590ae1582003d0780d81a8340640c01782e0440840f01d03806809812),(recBits% 11 0x34ae95517a2d451e23c1780b51692d15a0a614b295528a2543a853c878cf016c2d65a0a714d2962e05b8b616a2d0570ac1562a0538a614a1ec3d0780bc1742e0590ae1582a84007c0f01b0350680c41802f05a0841001f03a0700d81a03204c09010),(recBits% 11 0x34ae94d28a2f45a8abc4784f056a2d25a0a614b295512a1d432853c878cf09e02d85acb51692d0538a694c2965285c0b716a2b4558aa1522985287c0f41e02f05d0b81682c0570aa0fc1f03d06c0d41a0330620c01782e05a0881001f03a0700d81a0260480880f)]
theorem table35 : correct roots z35.1 d35 k35 = true := by decide +kernel
theorem single35 : fast roots z35.1 z35.2 d35 k35 1 = true := by decide +kernel
def q35 := quick z35.1 z35.2 d35 k35 2
theorem step35_0 : (pairRows.take 40).all q35 = true := by decide +kernel
theorem step35_1 : ((pairRows.drop 40).take 40).all q35 = true := by decide +kernel
theorem step35_2 : ((pairRows.drop 40).drop 40).all q35 = true := by decide +kernel
theorem double35 : fast roots z35.1 z35.2 d35 k35 2 = true := by
  change pairRows.all q35 = true
  apply joinRows 40 step35_0
  apply joinRows 40 step35_1
  exact step35_2

theorem tray35 : OddFour.Cells.check roots z35.1 z35.2 d35 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table35 single35 double35
theorem pass35 : certifyFull roots z35.1 z35.2 d35 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray35,by decide +kernel⟩
theorem ready35 : readyFull (base roots) (OddTwo.Small.colour z35.1) z35.2 := wordFull lab tri pass35
def batch : Palette := [z32, z33, z34, z35]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready32
  · exact ready33
  · exact ready34
  · exact ready35
end EFL13M33Three.QuadNine.OddFive.Cells.Y8.B32


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y8.B36
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [84, 168, 304, 321, 386]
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

def z36 : ℕ × Shade := ((recBits% 11 0xe09c114161142184104d812a148084908a1040c810c11802a45449190a2124204908810c214420620c012c228440620c0150240340600700d), 2)
def d36 : Data := ⟨![[(3, 0), (4, 7), (5, 3), (7, 8), (8, 6)], [(0, 8), (2, 1), (4, 4), (5, 6), (6, 0)], [(3, 6), (5, 8), (6, 1), (7, 0), (8, 4)], [(0, 4), (1, 0), (6, 3), (7, 6), (8, 1)]], ![[[264]], [[5], [36], [36, 72]], [[72], [192]], [[3], [192], [34, 192]]]⟩
def k36 : Cache := ![(recBits% 11 0x695d2aa2d4568a3c4784f05e02d45a4b414c296528a2543a8650a790f19e13c05b0b516929c534a614a1702dc5a8b415c2b4558aa1522a05287c0f61e82f05c0b41642c0550800fc1e83606a0d0198310600bc170220420800f81e03a0700d81a0240440800f),(recBits% 11 0x69652ba554a694518a2f459e1bc1780b5169ad0530a5d4b294512a2143a863c4784f016b2d45a4a694c2965285c0b415c2b0550a914e2983e07b0f21e02f05d0b61642c0560800fc1f03c06c0d4198320620c0178220420800f01c03604c08810),(recBits% 11 0x695d2aa5345e8b514782f016a2d15a0a614b295528a2543a8650a790f19e02d85aca714d2965285b8b61682b8568aa1522a0538a50f81ec3d0790bc1742e05a0b21602b8560aa1001f83e07a0d41a0330620c0170220420800f81e03a06c0d01902604808810),(recBits% 11 0xd2ba554a694517a2d4568a3c4782b4968ad0530a594aa94512a1d431e43c6784f016c2d65a4b414e29a5285c0b716c2d4568ac1542a4540a714c1f03d87a0f21e02f05d0b81682c8580ac1001f83d0780d81a8340600bc170220420800f01d03806c09811)]
theorem table36 : correct roots z36.1 d36 k36 = true := by decide +kernel
theorem single36 : fast roots z36.1 z36.2 d36 k36 1 = true := by decide +kernel
def q36 := quick z36.1 z36.2 d36 k36 2
theorem step36_0 : (pairRows.take 40).all q36 = true := by decide +kernel
theorem step36_1 : ((pairRows.drop 40).take 40).all q36 = true := by decide +kernel
theorem step36_2 : ((pairRows.drop 40).drop 40).all q36 = true := by decide +kernel
theorem double36 : fast roots z36.1 z36.2 d36 k36 2 = true := by
  change pairRows.all q36 = true
  apply joinRows 40 step36_0
  apply joinRows 40 step36_1
  exact step36_2

theorem tray36 : OddFour.Cells.check roots z36.1 z36.2 d36 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table36 single36 double36
theorem pass36 : certifyFull roots z36.1 z36.2 d36 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray36,by decide +kernel⟩
theorem ready36 : readyFull (base roots) (OddTwo.Small.colour z36.1) z36.2 := wordFull lab tri pass36
def z37 : ℕ × Shade := ((recBits% 11 0x382b04d0698308209b03542a8109210408608c01522a25409090921024045089110218428630901142203204c0900c80f), 7)
def d37 : Data := ⟨![[(1, 5), (4, 6), (5, 4), (6, 1), (8, 0)], [(3, 6), (4, 5), (5, 0), (7, 4), (8, 3)], [(2, 3), (4, 4), (5, 8), (6, 6), (7, 2)], [(0, 2), (1, 4), (2, 6), (6, 0), (8, 5)]], ![[[18], [96], [96, 144]], [[144], [144, 264]], [[192], [12, 192], [17, 192]], [[5], [6], [6, 96]]]⟩
def k37 : Cache := ![(recBits% 11 0xd2aa534a28bd16a2b451e23c2782f0169ad25a0a614ba9652aa2543a8650a790f096c2d45a4b414e29852c5c0b51682b8568ab1522a05287c0f61e83c05e0b81642c0570aa1001f83d0780d41a0330620c01782e0440841001f03806c0d01902604808810),(recBits% 11 0x34ae95529a2f45a8ad14788f09e0bc05a8b414c296528a2543a8650a790f19e02d85acb516929a530a594a1702dc5a8b415c2b4558aa1522a05307c0f61e82f05d0b81682c0570aa1001f03d06c0d4198310600bc1102104007c0f01d0380680c8130240440800f),(recBits% 11 0xd2ca574aa94d28a3145e8abc1780b4d692d052ea594aa8850ea19429e43c2780b51692d0538a614b1702dc5a8ae15a2ac550a914c2943e07b0f01782e85c0b41642c0570800fc1f03606a0d0198320620c01782e05a0841001f03a0700d81a0260480800f),(recBits% 11 0x34ae95529a5145e8ad14788f09e0bc05a8b4968ad052ea554a289510a1d431e23c2780b616a2d2538a614a1702dc5a8b415c2b4560aa1522a05307c0f61e83c8780bc1742e05a0b21602b8560800fc1e0360680c81802f05c0881081d03404c09011)]
theorem table37 : correct roots z37.1 d37 k37 = true := by decide +kernel
theorem single37 : fast roots z37.1 z37.2 d37 k37 1 = true := by decide +kernel
def q37 := quick z37.1 z37.2 d37 k37 2
theorem step37_0 : (pairRows.take 40).all q37 = true := by decide +kernel
theorem step37_1 : ((pairRows.drop 40).take 40).all q37 = true := by decide +kernel
theorem step37_2 : ((pairRows.drop 40).drop 40).all q37 = true := by decide +kernel
theorem double37 : fast roots z37.1 z37.2 d37 k37 2 = true := by
  change pairRows.all q37 = true
  apply joinRows 40 step37_0
  apply joinRows 40 step37_1
  exact step37_2

theorem tray37 : OddFour.Cells.check roots z37.1 z37.2 d37 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table37 single37 double37
theorem pass37 : certifyFull roots z37.1 z37.2 d37 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray37,by decide +kernel⟩
theorem ready37 : readyFull (base roots) (OddTwo.Small.colour z37.1) z37.2 := wordFull lab tri pass37
def z38 : ℕ × Shade := ((recBits% 11 0x1c1541a82d04847046082a25429052021040c810c11532424248409111621442060094120228320600980d0190300580a80c), 0)
def d38 : Data := ⟨![[(2, 4), (3, 3), (4, 6), (7, 7), (8, 2)], [(1, 6), (3, 7), (5, 5), (7, 2), (8, 1)], [(0, 8), (4, 4), (5, 7), (6, 5), (8, 6)], [(1, 2), (4, 7), (5, 1), (7, 8), (8, 5)]], ![[[144], [260], [36, 144]], [], [[96], [5, 96], [96, 264]], [[18], [34], [18, 132]]]⟩
def k38 : Cache := ![(recBits% 11 0x1a574aa94517a2cf11e13c1780b516829852ca5544a8750ca14f21e33c4784b596a2d0538a694c2942dc5b0b515c2b4560ab1542a4540a714a1f03d8780bc1742d85a0b01582a84007e0f81b0350680c81883005e0881001f03a0700d0130240440800f),(recBits% 11 0x1a574aa94517a2d4568a3c4784f05e02d45a4b456829652aa5144a8650a790f19e13c05b0b516829c534a614b1702d45a0ae15a2ac548a814c2943d87a0f01782e85b0b215c2b0550800fc1e03606a0d01883005e0b4110210400740e01b03404808810),(recBits% 11 0x1a574aa94d17a2d4568a3c4784f05e02d45a6b496829852ea594aa94512a1d431e43c05b0b51692d0538a614b2942e05b8b51682b8568ab1522a05307c0f61e83c05e0b81682c8580ae1001f03d0780d81a8340660c81883005e0881081f03c0700d81a02604808810),(recBits% 11 0xd2aa534a28bd16a2b451e23c2782f016a2d25a0a614aa9450ea19429e43c6784f016c2d65a8b494e29a530a58b816e2d4570ab1522a0530a50f81ec3c05d0b81642c05707e0f81e83c06c0d41a0330620c01782e05a0881082003a0700d81a03204c09010)]
theorem table38 : correct roots z38.1 d38 k38 = true := by decide +kernel
theorem single38 : fast roots z38.1 z38.2 d38 k38 1 = true := by decide +kernel
def q38 := quick z38.1 z38.2 d38 k38 2
theorem step38_0 : (pairRows.take 40).all q38 = true := by decide +kernel
theorem step38_1 : ((pairRows.drop 40).take 40).all q38 = true := by decide +kernel
theorem step38_2 : ((pairRows.drop 40).drop 40).all q38 = true := by decide +kernel
theorem double38 : fast roots z38.1 z38.2 d38 k38 2 = true := by
  change pairRows.all q38 = true
  apply joinRows 40 step38_0
  apply joinRows 40 step38_1
  exact step38_2

theorem tray38 : OddFour.Cells.check roots z38.1 z38.2 d38 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table38 single38 double38
theorem pass38 : certifyFull roots z38.1 z38.2 d38 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray38,by decide +kernel⟩
theorem ready38 : readyFull (base roots) (OddTwo.Small.colour z38.1) z38.2 := wordFull lab tri pass38
def batch : Palette := [z36, z37, z38]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ready36
  · exact ready37
  · exact ready38
end EFL13M33Three.QuadNine.OddFive.Cells.Y8.B36
