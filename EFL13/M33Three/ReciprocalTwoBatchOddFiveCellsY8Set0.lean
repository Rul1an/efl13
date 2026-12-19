module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y8.B0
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

def z0 : ℕ × Shade := ((recBits% 11 0x7054c298108209411820c09802a1422841021802a6488849081242444508911021831061090114220320600ac130250480540700d), 1)
def d0 : Data := ⟨![[(1, 5), (3, 0), (4, 4), (6, 6), (8, 8)], [(0, 8), (4, 7), (5, 3), (6, 2), (8, 6)], [(0, 5), (3, 3), (5, 0), (7, 8), (8, 2)], [(2, 4), (4, 2), (5, 8), (7, 7), (8, 3)]], ![[[10], [24], [72]], [[17]], [], [[132], [260]]]⟩
def k0 : Cache := ![(recBits% 11 0xd2ba554a28bd16a2b451e23c2782b5169ad0530a5d4b295528a254428750ca14f21e23c2780b616829c530a58b816c2d45a0ae15a2b0558a91502985287c0f01782e85b0b21602b0550800fc1f0350680c41802f05a0881082003a0700d81a03204c08810),(recBits% 11 0x695d2aa534a28bd16a28f11e13c1780b5169ad25a0a614ba95528a254428750c790f09e02d85a8b496829c52ca50b716a2d0570ad1542a4540a60f61e83c05e0ba1702d0590b01001f83e07a0f01b0350680cc1883005e0881082003e0780e81b03404808810),(recBits% 11 0x695d2aa5145e8b515a28f11e13c15a8b456829852ca5144a8750c790f19e13c05b0b596a2d0538a694c2942e05b8b51682b8568ab1542a4540a60f81ec3d0780bc1742e05b0b41642c0570800fc1f0360680c81883005e0881081f03c0700d81a02604808810),(recBits% 11 0x34ae95529a5145a8abc4784f05e02d45a4b414b295512a1d432853c878cf09e02d85acb516929a530a594a1702dc5a8ae1562a8548a814c1f03d87a0f01782e85c0b41602b8550800fc1f03d06c0d4198320620bc1702d0440841001f03a0700d8130240440800f)]
theorem table0 : correct roots z0.1 d0 k0 = true := by decide +kernel
theorem single0 : fast roots z0.1 z0.2 d0 k0 1 = true := by decide +kernel
def q0 := quick z0.1 z0.2 d0 k0 2
theorem step0_0 : (pairRows.take 40).all q0 = true := by decide +kernel
theorem step0_1 : ((pairRows.drop 40).take 40).all q0 = true := by decide +kernel
theorem step0_2 : ((pairRows.drop 40).drop 40).all q0 = true := by decide +kernel
theorem double0 : fast roots z0.1 z0.2 d0 k0 2 = true := by
  change pairRows.all q0 = true
  apply joinRows 40 step0_0
  apply joinRows 40 step0_1
  exact step0_2

theorem tray0 : OddFour.Cells.check roots z0.1 z0.2 d0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table0 single0 double0
theorem pass0 : certifyFull roots z0.1 z0.2 d0 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray0,by decide +kernel⟩
theorem ready0 : readyFull (base roots) (OddTwo.Small.colour z0.1) z0.2 := wordFull lab tri pass0
def z1 : ℕ × Shade := ((recBits% 11 0x382b04e08a0f30209411604c0550a4340a810c11802a4480849081242444808a10c21430860092118228440660a8148260480680c015), 8)
def d1 : Data := ⟨![[(1, 1), (5, 0), (6, 7), (7, 4), (8, 5)], [(3, 7), (4, 0), (5, 3), (7, 1), (8, 4)], [(2, 1), (4, 6), (6, 2), (7, 5), (8, 3)], [(0, 1), (2, 3), (4, 5), (6, 0), (8, 2)]], ![[[34], [96]], [[24], [264], [129, 264]], [[192], [260], [96, 260]], [[5], [5, 96]]]⟩
def k1 : Cache := ![(recBits% 11 0x34ae95528a2f45a8ad14788f05e02d45a4b456829852ca5144a8750ca14f19e02d85acb494e29a52c5c0b71682b8560a915029c5287c0f61e83c8780bc1742e05b0b21602b0550800fc1f03d0780d81a8340660c01782e05a0841001f03a0700d81a03204c09011),(recBits% 11 0x34ae95517a2d4568a3c4784f05e02d45a4b414c296528a25432853c878cf09e02d85a8b494e29a52ca50b816e2d4568ab1542a4540a614a1f03d85e0ba1702d0590b015c2003f07c0f41b0350680cc1883005e0b81102104007c0f01d03806c0d0190260480880f),(recBits% 11 0x1a574aa94d28a2f459e23c05a8b496829852ca5543a8650a790f09e02d85acb494d2965285c0b716c2d4570ad1582ac550a915029c5287b0f41e02f05d0b41642c0570aa1001f83e07a0d81a8340640c41782e05a0881001f03a0700d0130240440800f),(recBits% 11 0x34aa94d28a2f45a8a3c4784f05e02d45a6b456829852ca5144a8850e790f09e02d85a8b494e2985285c0b716c2d0570ad1582ac550a915029c5307c0f61e02e85b0b41642c0560800fc1f03c06c0d41a0330640c41802e0440840f01c03604c08810)]
theorem table1 : correct roots z1.1 d1 k1 = true := by decide +kernel
theorem single1 : fast roots z1.1 z1.2 d1 k1 1 = true := by decide +kernel
def q1 := quick z1.1 z1.2 d1 k1 2
theorem step1_0 : (pairRows.take 40).all q1 = true := by decide +kernel
theorem step1_1 : ((pairRows.drop 40).take 40).all q1 = true := by decide +kernel
theorem step1_2 : ((pairRows.drop 40).drop 40).all q1 = true := by decide +kernel
theorem double1 : fast roots z1.1 z1.2 d1 k1 2 = true := by
  change pairRows.all q1 = true
  apply joinRows 40 step1_0
  apply joinRows 40 step1_1
  exact step1_2

theorem tray1 : OddFour.Cells.check roots z1.1 z1.2 d1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table1 single1 double1
theorem pass1 : certifyFull roots z1.1 z1.2 d1 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray1,by decide +kernel⟩
theorem ready1 : readyFull (base roots) (OddTwo.Small.colour z1.1) z1.2 := wordFull lab tri pass1
def z2 : ℕ × Shade := ((recBits% 11 0x704e08a0d30a60420822c0d50a424828490820640a810a812224248085109124244440851081843004b08a0a8130250340640c017), 1)
def d2 : Data := ⟨![[(1, 2), (3, 5), (6, 3), (7, 4), (8, 8)], [(3, 8), (4, 0), (5, 4), (6, 2), (8, 7)], [(2, 4), (4, 7), (5, 8), (6, 5), (8, 6)], [(1, 5), (2, 3), (4, 4), (5, 7), (8, 0)]], ![[[10], [192], [10, 192]], [[72], [96]], [[36], [36, 72]], [[6]]]⟩
def k2 : Cache := ![(recBits% 11 0x695d2aa5145e8b515782f016a2d25a2b414c296528a2543a8650a790f19e13c05b0b596829c534a58b816e2d85a8b415c2b4560ab1522a0530a50f81ec3c05d0b816c2c8580ae1582003f07c0f01b0340620c01782d0440841001f03806c0d01902604808810),(recBits% 11 0xd2ba554a68b515a28f11e13c15a8b4d692d0530a5d4b295528a2143a8650a790f016a2d2538a614b2942e05b8b51682b8568ab1542a4540a614a1f03d87a0bc1742e0590ae1542003f07c0d81a8330620c01782e0420800f81e03a0700d81a0260480880f),(recBits% 11 0xd2ba554a694517a2d455e23c1780b4d692d0530a594aa89510a1d429e43c2780b616a2d0530a594a16e2d4570ad1562a8548a814c2943e07b0f41e02f05d0b41642c0570aa1001f83e07a0d81a8340660c01782e05a0881082003a0700d0130240440800f),(recBits% 11 0xd2ba554a694517a2d451e23c3784f05e02d45a6b456829852ea5944a8750ca14f11e13c05b0b51692d0538a694c2962e05b0b415c2b0558a914e2943e07b0f01782e85b0b21602b05507e0f81e03606a0cc1883005e0b8168220400740e01b03204808810)]
theorem table2 : correct roots z2.1 d2 k2 = true := by decide +kernel
theorem single2 : fast roots z2.1 z2.2 d2 k2 1 = true := by decide +kernel
def q2 := quick z2.1 z2.2 d2 k2 2
theorem step2_0 : (pairRows.take 40).all q2 = true := by decide +kernel
theorem step2_1 : ((pairRows.drop 40).take 40).all q2 = true := by decide +kernel
theorem step2_2 : ((pairRows.drop 40).drop 40).all q2 = true := by decide +kernel
theorem double2 : fast roots z2.1 z2.2 d2 k2 2 = true := by
  change pairRows.all q2 = true
  apply joinRows 40 step2_0
  apply joinRows 40 step2_1
  exact step2_2

theorem tray2 : OddFour.Cells.check roots z2.1 z2.2 d2 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table2 single2 double2
theorem pass2 : certifyFull roots z2.1 z2.2 d2 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray2,by decide +kernel⟩
theorem ready2 : readyFull (base roots) (OddTwo.Small.colour z2.1) z2.2 := wordFull lab tri pass2
def z3 : ℕ × Shade := ((recBits% 11 0x382a82c2184104181aa048490520206408608a8950244484851081222244408610a1842504908e0c81802b04c0941201a0320600b00c), 4)
def d3 : Data := ⟨![[(3, 0), (4, 1), (5, 8), (7, 6), (8, 5)], [(1, 0), (4, 5), (6, 1), (7, 2), (8, 8)], [(0, 3), (2, 8), (5, 5), (6, 0), (8, 7)], [(0, 0), (1, 2), (5, 7), (7, 3), (8, 6)]], ![[], [[66], [192], [18, 192]], [], [[33], [34]]]⟩
def k3 : Cache := ![(recBits% 11 0xd2ba554a68bd16a28f11e0bc05a8b496829852ca5543a8650a790f19e13c05b0b516929a530a594a1702dc5a8b415c2b4558aa1522985287c0f61e82f05c0b41642c05507e0f81e83606a0cc1883005e0b81102104007c0f01d03806c0d0190260480880f),(recBits% 11 0x695d2aa534a28bd15a28f05e02d45a4b414c29652aa2543a853c878cf09e02d85acb496829c5345c0b616a2d0570ad1582ac548a814e2985287c0f41e02f05d0b81602b8550800fc1f03c06a0d0198310600bc1702d0440841001f03a0700d81a03204c09010),(recBits% 11 0x34ae95529a2f45a8a3c4784f0169ad25a2b414c296528a25442863c8784f016c2d45a4b414e2965285c0b71682b8568ab1522a05307c0f61e83c8780bc1742e05b0b41642c0570800fc1e03606a0d01903005e0b81082003c0740e01b02604808810),(recBits% 11 0x1a554a694517a2d4568a3c4784f05e02d45a2b414c29652aa2543a863c878cf09e02d65a8b496829c534a614a1702dc5a0ae1542a05307c0f61e83c05d0b81682c8580ae1582003f07c0f41e03606a0d0190310600b81102103c0740e01b03404c09011)]
theorem table3 : correct roots z3.1 d3 k3 = true := by decide +kernel
theorem single3 : fast roots z3.1 z3.2 d3 k3 1 = true := by decide +kernel
def q3 := quick z3.1 z3.2 d3 k3 2
theorem step3_0 : (pairRows.take 40).all q3 = true := by decide +kernel
theorem step3_1 : ((pairRows.drop 40).take 40).all q3 = true := by decide +kernel
theorem step3_2 : ((pairRows.drop 40).drop 40).all q3 = true := by decide +kernel
theorem double3 : fast roots z3.1 z3.2 d3 k3 2 = true := by
  change pairRows.all q3 = true
  apply joinRows 40 step3_0
  apply joinRows 40 step3_1
  exact step3_2

theorem tray3 : OddFour.Cells.check roots z3.1 z3.2 d3 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table3 single3 double3
theorem pass3 : certifyFull roots z3.1 z3.2 d3 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray3,by decide +kernel⟩
theorem ready3 : readyFull (base roots) (OddTwo.Small.colour z3.1) z3.2 := wordFull lab tri pass3
def batch : Palette := [z0, z1, z2, z3]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
end EFL13M33Three.QuadNine.OddFive.Cells.Y8.B0


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y8.B4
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

def z4 : ℕ × Shade := ((recBits% 11 0xe0ba0b30a09411604a8550240424845082064086009190a2124204988610a21031061094120228440640c0148240300580700d), 1)
def d4 : Data := ⟨![[(1, 4), (2, 2), (4, 8), (6, 5), (8, 3)], [(0, 0), (4, 7), (5, 2), (7, 6), (8, 5)], [(0, 8), (3, 7), (4, 2), (5, 6), (7, 0)], [(3, 4), (5, 5), (6, 6), (7, 2), (8, 7)]], ![[[18], [18, 260]], [[33], [129], [33, 260]], [[24], [33], [24, 129]], [[192], [33, 192]]]⟩
def k4 : Cache := ![(recBits% 11 0x695d2aa534a28bd16a28f11e13c15a8b4d68ad0530a5d4b294512a1d432853c8788f09e02d85a4b414e29852c5c0b71682b8568ac1562a4540a714c2943e07b0f21e02f05b0b01582a84007c0f01b0350680c41802f05c0b4110210400740e01b02604808810),(recBits% 11 0xd2ba554a68b515a28f11e13c1780b51692d0530a594a28750c790f19e13c05b0b596a2d25a0a714d2985285c0b716a2d0570ad1562a45407c0f41e02e85c0b41642c05707e0f81e83c06c0d4198320620c01782e0440841001f03c0740e01b03404c08810),(recBits% 11 0x695d2aa514628b515a28f0de13c1780b4d68ad052ea594a28850ea18f21e23c2780b616b2d4538a694c2942e05b0b51582ac550a914e1f03c05e0ba16c2d0590b01582003f07c0f01b0350640c41802f0440841001f03c0740e01b03404c08810),(recBits% 11 0xd2ba554a68bd15a28f11e0ad45a4b456829652aa5144a8750a790f19e02d85acb494d2965285c0b716c2d0570ad1582a8540a714a1f03d8790bc1742e05a0b21602b8560aa1001f83e06c0d0198310600bc170220420800f81e03a0700d81a0260480800f)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x1c158270450598530210413542a8120a1240e600a915124442c4909112021831849090118228440620a81481a0300540a00c), 8)
def d5 : Data := ⟨![[(1, 4), (4, 1), (5, 6), (6, 5), (8, 3)], [(2, 0), (3, 7), (5, 2), (7, 5), (8, 6)], [(0, 6), (3, 5), (4, 4), (6, 3), (7, 1)], [(0, 5), (1, 2), (6, 7), (7, 6), (8, 4)]], ![[[18], [96], [18, 96]], [[12], [36]], [[72], [3, 72]], []]⟩
def k5 : Cache := ![(recBits% 11 0x34ae95528a2f45a8ad14788f09e0bc05a8b4d692d0530a5d4b295512a2143a8650a790f016c2d45a4a714c2962e05b8b51682b8568ab1522a05307c0f61e83c05d0b81642c0570aa1001f83e07a0f01b0350660c41802f05c0b41102003e0700d81a03204c09011),(recBits% 11 0x695d2aa5145e8b515788f09e0ad45a2b414c29652aa2543a8650a790f19e13c05b0b596a2d0538a694c2965285c0b715c2b4558a91502985287c0f61e83c05e0ba1702d85a0b21602b8550800fc1a8340640c41802f0440800f81d03806c0d0130240440800f),(recBits% 11 0x34ae95528a3145e8b515a28f09e0bc05a6b456829752aa514428750c788f09e02d85a0a714c2965285c0b716c2d45a0ae15a2b0558aa1522a05307c0f61e02f05b0b41642c0560800fc1f03c06c0d41a0310600bc110210400780e81b03404808810),(recBits% 11 0x695d2aa534a28bd16a2b451e23c1780b51692d052ca554a28950ea18f21e33c2780b59692d0538a694a1702dc5a8b415c2b4560aa15029c5307c0f61e83c8780bc1742e05a0b21602b04007e0f81e0360680c81883005e0b8110210400740e01b03404c09011)]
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
def z6 : ℕ × Shade := ((recBits% 11 0x382683cc084308209411604a8d08a10408604a91512a04248409212021842862094124230440600a8140250340380680c), 1)
def d6 : Data := ⟨![[(3, 6), (4, 8), (5, 7), (6, 5), (8, 0)], [(2, 8), (3, 7), (5, 4), (7, 6), (8, 5)], [(1, 8), (4, 2), (5, 3), (7, 7), (8, 4)], [(0, 3), (2, 2), (6, 6), (7, 5), (8, 7)]], ![[[72]], [[36], [260], [24, 260]], [], [[132], [260], [17, 260]]]⟩
def k6 : Cache := ![(recBits% 11 0x695d2aa5345e8b515788f09e0bc05a6b496829852ea594aa94512a2143a8650a790f09e02d45a4a714c2965285c0b51682b4558aa1522a05307c0f61e82f05d0b81642b8550800fc1f03d06c0d0198310600bc170220420800f81e03806c0d0190260480800f),(recBits% 11 0xd2ba554a28b515788f05e02d45a4b456829852ca5544a8750ca14f21e33c2780b616b2d45a0a714d29852ca50b716a2b8568ab1542a4530a50f81ec3c05e0b816c2d0580ae1582a84007e0f81a8340640c41802f05a0881081f03a0700d81a0260480880f),(recBits% 11 0x1a574a694517a2d4568a3c2782f016a2d25a0a614aa94512a1d432853c878cf016c2d65a8b496829c534a58b816e2d45a0ae15a2ac548a814c2943d87a0f01782e85c0b21602b8550800fc1f03d0780d81a8340660c41802f05a0841001f03a0700d81a03204c08810),(recBits% 11 0x34ae95529a2f451e23c1780b51692d15a0a614b28950ea18f21e33c05b0b59692d0538a694b1702d85a0ae15a2b0558aa1522a05307c0f61e83c8780bc1742d85a0b215c2b04007e0f81e0360680cc190310600bc110210400780e81c03604808810)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x1c1541a82d0498330211421820c0d50a4248284508204304600a890921024c440860c011c190310600ac130240340600700d), 1)
def d7 : Data := ⟨![[(1, 2), (2, 6), (5, 7), (6, 4), (8, 8)], [(2, 4), (3, 3), (4, 7), (5, 0), (8, 5)], [(3, 4), (4, 5), (5, 6), (7, 0), (8, 2)], [(0, 3), (4, 4), (6, 6), (7, 5), (8, 0)]], ![[[36], [36, 66]], [[12], [12, 96]], [[144], [264], [18, 264]], [[144], [5, 144]]]⟩
def k7 : Cache := ![(recBits% 11 0x695d2aa5145e8b514784f05e02d45a6b496829852ea594a289510a1d432853c8784f016c2d45a4b414e29852c5b8b415c2b4558a914c2943e07b0f41e43c05e0ba1702d8580ae1582a84007e0f01a8340660c41802f05c0b4110210400740e01b03204c09011),(recBits% 11 0xd2ba554a28bd16a2af11e1bc2782f016a2d35a2b414c29752ca254428750ca14f11e13c05b0b516829c534a614a1702d85a8ae1582ac550a914e2983e07b0f01782d85a0b21602b0550800fc1b0350680c81802f05a0841001f03a06c0d0130240440800f),(recBits% 11 0x34ae94d17a2d4568a3c4784f05e02d45a0a614b295528a2543a8650a790f19e02d85a8b494e29a530a594a1702dc5a8b415c2b4558aa1522a05307c0f61e82f05c0b41642c0570aa1001f83e07a0d81a8340660c41802f0440841001e03a06c0d0190260480800f),(recBits% 11 0xd2ba534a28bd16a2b451e23c1780b516829852ca5544a8750c790f09e02d65a4b414e29a52c5c0b716c2d45a0ae15a2b0558aa1522a05387c0f61e83c05d0b81682c8580ae1001f83e07a0f01b0350680cc1903105e0b81102003e0780e01b03404c09010)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y8.B4


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y8.B8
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

def z8 : ℕ × Shade := ((recBits% 11 0x382283cc2983302114208250458130160090908a1040c814c11522a04849010a2122444508810818c248300540a4140250360580680c), 7)
def d8 : Data := ⟨![[(1, 0), (3, 4), (4, 6), (5, 3), (8, 2)], [(0, 5), (2, 0), (5, 8), (6, 1), (7, 2)], [(1, 4), (4, 1), (6, 0), (7, 5), (8, 3)], [(4, 3), (5, 6), (6, 2), (7, 8), (8, 0)]], ![[[18], [18, 72], [18, 96]], [[33], [36], [33, 132]], [[144], [72, 144]], []]⟩
def k8 : Cache := ![(recBits% 11 0x695d2aa5145e8ad14788f0de13c1780b5169ad0530a594aa94512a21432853c8788f016c2d45a0a714d2962d85a8b415c2b0558a914e2985287c0f61e02e85b0b21602b04007e0f81e03606a0d01802f05a0881082003e0740e01b03204c08810),(recBits% 11 0x34b295d2aa534628bd16a28f09e0bc05a6b4968ad052ea594a28850ea18f21e13c05b0b51692d0538a614b2942dc5a0ae15a2ac548a60f81ec3c8780ba1702d85a0b21602b84007c0f01b0350680cc1903005e0b81102103c0740e01b02604808810),(recBits% 11 0x695529a5145e8b515a28f11e0bc05a8b494b295528a2543a8650a790f19e12d65a4b414e29a52c5c0b716c2d45a0ae1582ac548a814e2943e07b0f41e02f05d0b81642c0550800fc1f03c06c0d41a0330620c01782e05a0881082003e0740e01b03404808810),(recBits% 11 0x34ae95529a5145e8b514788f05e02d45a4b454c29652aa2543a853c878cf016c2d65a4a714d2942e05b8b415c2b4560aa1522a0538a50f81e83c85e0ba16c2c0570ac1001f83e07a0f01b0350680cc190310600b81682204007c0f01d03806c0d01902604808810)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x1c1341a82d0498708a0941060090920a1242284102a04304600a91232144244888a10c21431060092120220310600a81482804a0600700c), 5)
def d9 : Data := ⟨![[(0, 8), (2, 6), (5, 1), (6, 0), (8, 3)], [(1, 8), (3, 6), (4, 2), (5, 7), (8, 1)], [(0, 4), (2, 8), (4, 0), (5, 3), (6, 2)], [(3, 1), (4, 7), (6, 3), (7, 4), (8, 0)]], ![[[5], [33]], [[10], [10, 17]], [[5], [36], [17, 36]], [[192], [264], [18, 264]]]⟩
def k9 : Cache := ![(recBits% 11 0x1a574aa94d28a2f45a8a3c4782f016a2d35a4b414c29752ca514428750c790f09e02d85a8b494e2985285c0b71682b8568ab1542a45407c0f61e83c8780ba1702d85a0b21602b03f07c0f01b0350680cc190310600bc170220420780e81b02604808810),(recBits% 11 0x1a574aa94517a2d4568a3c3784f05e02d45a6b414c29652aa5144a8850ea19429e43c4784f016c2d65a8a714d2982e05a8b415c2b0558a914e2943e07b0f01782e85b0b01582a84007e0f81e0360680c41802d0420800f81d03806c0d01902604808810),(recBits% 11 0x1a594ae95529a3145e8b514786f09e0bc05a8b4d68ad0530a5d4b294512a1d431e23c2780b596a2d0534a614b2942d85a0ae1582ac548a714c1f03d8790f01782d85a0b21602b04007c0f01b0350680cc1903005e0b8110210400780e81c02604808810),(recBits% 11 0x695529a2f45a8ad14788f056a2d25a0a614b294512a19429e43c6784f016c2d65a4a714d2965285c0b716c2d45a0ae1582ac550a915029c530a50f81ec3d05e0ba1682c8580ae1001f83d06c0d41a0310600bc170220420800f81c0360680c8130240440800f)]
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
def z10 : ℕ × Shade := ((recBits% 11 0x341a824c384104a08b01542a81212414248450820430054891121240428848911141842504808c114220320600ac130250300540a00d), 1)
def d10 : Data := ⟨![[(2, 8), (3, 0), (5, 6), (7, 5), (8, 4)], [(0, 4), (4, 0), (5, 7), (6, 8), (8, 3)], [(1, 7), (4, 3), (6, 0), (7, 4), (8, 2)], [(3, 4), (5, 5), (6, 3), (7, 8), (8, 7)]], ![[[12], [260], [12, 34]], [[17], [33]], [[192], [17, 192], [18, 192]], [[72]]]⟩
def k10 : Cache := ![(recBits% 11 0x695d2aa5145e8abc4784f05e02d45a2b414c29652aa2543a8650a790f19e13c05b0b596a2d0538a694b2942e05b8b515a2ac550a91502943e07b0f41e02f05c0b61682c8580ae1582a84007c0d81a8340620c0168220420800f81d03806c0d0130240440800f),(recBits% 11 0x695d2aa534a28bd16a2b451e23c2782f016a2d35a4b414c29752aa5144a8850ea18f21e13c05b0b496829c530a594a1702dc5a8b415c2b4558a91501f03d87a0f01782e85c0b41642c04007e0f81e83c06c0d0198320620c01782e0440841001f03c0700d81a02604808810),(recBits% 11 0x34ae95529a5145e8b515a28f05e02d45a4b414c29652aa2543a8650a790f19e13c05b0b596929c534a58b716c2d45a0ae1582ac548a814c2943d87a0f01782e85c0b21602b84007e0f81e83c06c0d41a0330620c01782e05a0881082003e0740e01b03204808810),(recBits% 11 0xd2ba554a68bd16a2b451e23c1780b51692d15a0a594aa94512a1d432853c878cf016b2d2538a694b2942e05b8b61682b8568ac1522a0538a50f81ec3d0790bc1742e05a0b015c2b0550800fc1f0360680cc1883005e0b81102104007c0f01d0380680c8130240440800f)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x1c1141a60cc084508610411604c0150a42422841039802a45448589310c2103184a092120190300540a41201a02c0540a00d), 1)
def d11 : Data := ⟨![[(1, 3), (4, 2), (5, 7), (7, 0), (8, 6)], [(0, 3), (3, 4), (5, 6), (6, 2), (8, 5)], [(0, 6), (1, 5), (6, 3), (7, 7), (8, 0)], [(2, 0), (3, 3), (5, 4), (7, 6), (8, 8)]], ![[[18], [34], [34, 260]], [[33], [33, 72]], [[192], [17, 192]], [[36], [132], [10, 36]]]⟩
def k11 : Cache := ![(recBits% 11 0x34ae94d28a2f45a8a3c4784f05e02d45a4b414c29652aa2543a8650a790f19e13c05b0b51692d0538a694c2962e05b8b51682b8558a91502985287c0f61e83c05e0ba1642b8550800fc1f03d0780d41a0330620c01782e05a0881082003e0740e01a03204c09011),(recBits% 11 0x695d2aa5145a8ad14784f05e02d45a6b496829852ea594aa89510a1d431e43c2780b616a2d0538a614b2942e05b8b51682b8568ab1542a05307c0f61e83c05e0ba1702d85a0b21602b85607e0f81e03606a0c81883005e0881082003c0740e01b03404c08810),(recBits% 11 0x1a554a694517a2d4568a3c4780b51692d15a0a614aa94512a1d431e43c6784f016b2d25a0a714d2942e05b8b616a2d0568ac1542a4540a70f81ec3d0790f01782e05a0b015c2b04007e0f81e03606a0d01883005e0b8110210400780e81b03404c09011),(recBits% 11 0x1a574aa94517a2d455e23c2782f016a2d15a0a614b28750ca14f21e33c2780b616b2d4534a614b2942dc5a8ae15a2ac548a814c2943d87a0f01782e85c0b61682c8580ae1582003f07c0d81a0320620c01782d0440840f81d03806c0d0130240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y8.B8


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y8.B12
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

def z12 : ℕ × Shade := ((recBits% 11 0xe0ac1341a61c2082304180aa254090909a04302600a812312424445089110214310610c01241502604a0680c01602a0500680c), 4)
def d12 : Data := ⟨![[(1, 8), (4, 6), (5, 0), (7, 3), (8, 7)], [(1, 1), (3, 2), (4, 3), (7, 0), (8, 5)], [(2, 2), (3, 3), (4, 5), (6, 6), (8, 0)], [(0, 8), (5, 1), (6, 5), (7, 7), (8, 2)]], ![[[34]], [[18], [264], [17, 264]], [[12], [260]], [[33], [129], [192]]]⟩
def k12 : Cache := ![(recBits% 11 0x1a574aa94d28a2d4568a3c4784f05e02d45a4b414c29652aa2543a8650a790f09e02d85acb516929c534a58b816e2d0568ab1522a0530a50f61e83c05e0ba1702c8580aa1001f83d0780d81a8340660c41802f05a0881082003e0700d81a03204c08810),(recBits% 11 0x34ae95517a2b451e23c2780b5168ad0530a594aa94512a1d431e43c6784f016c2d65a8b414e29852c5c0b716c2d45a0ae15a2b0558a915029c5287c0f61e02f05d0b21582a84007c0f01b0350680c41802f05a0841001f03a0700d81a03204c09010),(recBits% 11 0x34ae95528a2f459e23c2782b5169ad15a0a614ba9652aa254428750ca14f21e23c05b0b516829852ca50b816c2d4570ad1582ac550a915029c5307c0f61e02f05d0b61602b05507e0f81b0350680c81882f05a0881081f03a0700d81a0260480880f),(recBits% 11 0x695d2aa5145e8b515a28f05e02d45a4b456829852ca5544a873c878cf016c2d65a4a714d2965285c0b716c2d0570ac1542a05387c0f41e43c05d0b816c2d0590b015c2b04007e0f81e83c06c0d41a0330640c41802f05c0881081f03c0740d81a02604808810)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x705609c1141a614c0840c0980243424845021802a2540911212404244988a1122143084a08c114190290500981201802c0540a00f), 5)
def d13 : Data := ⟨![[(0, 3), (1, 0), (4, 7), (6, 8), (8, 6)], [(0, 0), (3, 6), (5, 7), (7, 2), (8, 8)], [(3, 8), (5, 3), (6, 0), (7, 4), (8, 2)], [(2, 2), (4, 1), (5, 4), (6, 6), (8, 3)]], ![[[3], [17], [17, 66]], [[33], [33, 264]], [], [[96], [96, 260]]]⟩
def k13 : Cache := ![(recBits% 11 0xd2ba554a694517a2d451e23c2782f016a2d15a0a5d4b295528a254428750c790f11e13c05b0b496829c530a50b816c2d45a0ad1582a8548a814e2983e07b0f21e02f05d0b41602b04007e0f81e83c06c0d41a0310600bc170220420800f01d03806809811),(recBits% 11 0x34ae95528a2f45a8abc4784f05e02d25a2b414c296528a2543a863c878cf09e02d85acb414e29852ca50b716a2d0570ad1542a45307c0f41e02f05d0b816c2d0590b015c2003f07c0f01b0350680c81883005e0881082003e0780e81c03404808810),(recBits% 11 0x34ae95529a2f4568a3c4782f016a2d25a2a614b295528a2543a8650a790f19e02d85acb494d2965285c0b716c2b8568ac1542a0538a50f61e83c85e0b816c2d0590b015c2b0550800f81e83606a0d01883005e0b81102104007c0f01d03806c0d01902604808810),(recBits% 11 0x1a574aa94517a2d455e23c2782f016a2d35a4b414c29652aa254428750a790f016c2d45a4b414e29852c5c0b716a2b8558aa1522a05307c0f61e82f05d0b41642b8550800fc1e8350680cc190310600bc1702d0440841001d03806c0d0130240440800f)]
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
def z14 : ℕ × Shade := ((recBits% 11 0x382a82c2082504181301600a895024040a810c11812a448c84908126220430851081842504908c110188300540a41402604a0640a00f), 1)
def d14 : Data := ⟨![[(1, 5), (3, 0), (5, 2), (7, 8), (8, 7)], [(2, 7), (4, 3), (5, 4), (6, 0), (8, 6)], [(0, 4), (4, 7), (6, 5), (7, 6), (8, 3)], [(1, 0), (2, 6), (5, 3), (7, 2), (8, 8)]], ![[[10], [10, 36]], [[96], [12, 96]], [[17], [129], [192]], [[6], [36], [132]]]⟩
def k14 : Cache := ![(recBits% 11 0x1a574aa94517a2d455e13c1780b51692d15a0a614b294512a1d432853c878cf09e02d85a8b414e29a530a58b816a2d0570ad1562a0530a50f81ec3c05e0ba1702d8590b015c2b04007e0f81e0350680c41802f05a0881081f03a0700d81a03204c08810),(recBits% 11 0x34ae95529a5145e8b515788f09e0ad45a6b496829852ca5544a8850ea14f09e02d85a8b496829c530a50b816e2d4570ad1562a8548a814c1f03d87a0f01742e05a0b21602b8550800fc1f03606a0d01983005e0b8168220420800f81d03806c0d0130240440800f),(recBits% 11 0x695d2aa534a28bd15a28f11e02d45a4b414c29652aa5143a863c8784f016c2d65a4b414d2965285c0b716c2d45a0ae15a2b0558aa1522a05387c0f61e83c05e0b81682c85807e0f81e83c06c0d41a0320620bc170220420800f81e03a0700d81a02604808810),(recBits% 11 0x34ae95529a5145e8b514788f09e0bc05a8b4968ad0530a5944a8650a790f19e02d65a8b496829c534a58b71682b8568ab1522a0530a50f81e83c8780bc1742e0590b015c2b0550800fc1e03606a0d0198310600bc168220400740e01b03204808810)]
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
def z15 : ℕ × Shade := ((recBits% 11 0xe0b9833021142184104580b00544a8520a1040c608c09802a648884892120228420620c0118228440500940c81802c0540700c), 0)
def d15 : Data := ⟨![[(0, 3), (2, 7), (4, 4), (6, 1), (8, 5)], [(1, 6), (2, 4), (5, 8), (6, 5), (8, 1)], [(0, 8), (3, 3), (4, 6), (5, 2), (7, 7)], [(1, 7), (4, 1), (6, 6), (7, 5), (8, 4)]], ![[[17]], [[34], [36], [10, 36]], [[9], [17], [144]], []]⟩
def k15 : Cache := ![(recBits% 11 0xd2ba554a28bd16a28f11e13c15a8b4d68ad0530a594a289510a18f21e23c05b0b496829c530a594a16e2d85a0ae15a2ac550a914e2983d8790f01782e85b0b41642c04007e0f81e0360680cc190310600bc170220420800e81c03604808810),(recBits% 11 0xd2ba554a694517a2d451e23c2782f016a2d35a4b456829752ca5144a8850ea14f21e13c05b0b516829c530a58b81682b8568a814c2943e07a0f21e02f05d0b816c2c8580ae1582a84007e0f81e0350680cc1883005e0b8168220420800e81c03604c08810),(recBits% 11 0x34ae95528a3145a8ad14786f09e02d15a0a5d4b295528a2143a863c4784f016c2d65a8b414e29852ca50b816c2d45a0ae1582ac550a914e2983e07b0f01782e85b0b41602b04007e0f81e03606a0d01903105e0881082003c0740e01a02604808810),(recBits% 11 0x1a574aa94d17a2d4568a3c4782f016a2d25a0a614b29450ea19429e43c6784b59692d0538a694b1702d85a8b415a2b0558a915029c5287c0f41e02f05d0b81642c0570800fc1f03d0780d81a8340620c01782e05a0881082003e0740e01a03204c08810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y8.B12
