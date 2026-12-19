module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B0
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [98, 168, 336, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z0 : ℕ × Shade := ((recBits% 11 0xe13a85506a048281502602302600a855024241482504205244484891071802484888610818830051092120230450600a4130250480680c00e), 4)
def d0_0 : Data := ⟨![[(4, 0), (8, 2), (5, 8), (0, 3), (7, 6)], [(8, 3), (7, 0), (6, 1), (4, 8), (2, 7)], [(1, 8), (6, 3), (5, 2), (7, 1), (8, 5)], [(6, 2), (3, 8), (5, 7), (1, 1), (2, 3)]], ![[[17], [129], [48, 129]], [], [[192], [10, 192]], [[10], [12], [10, 36]]]⟩
def k0_0 : Cache := ![(recBits% 11 0x3692d1da0a594ae9550da1942a84d07a0af0de13c1780b4d692d151aa3145a8a50ea14b596a2d25a0ac1572ac554aa14928c5147a0f31e22dc5a8b41522985287c0f61e83c8680ce1982f05c0b615c2b04007e0f81e83c06c0d41a0320620bc1702d0440841001f03c0740d81a0260440800f),(recBits% 11 0x3692d1da2b434b295d2aa1d4368650ba13422833c4786f016a2d25a0a354628a512a2143a852d85acb49682ae554aa14928c5147a0f11e02dc5b0b51682a4540a714c2943e07a0f21e0330650c81782e05b0b215c2b05507e0f41e03606a0d0198320600bc1702d0420800f81e03806c0c8130240440800f),(recBits% 11 0x6d1da1b414ae95529a514368650ba0f41a82bc2780b51692d15a0a394628b512a194296c2d65a8b41582ae558aa14929051c7a0f11e02e05b8b51682a0530a50f61e83c8780d019c328640bc1742e0590b015c2b0550800f81e83c06c0d4198310600bc1702d0420800f81d03806c0d01902604808810),(recBits% 11 0x1b4968ed0da0a594ae95528a1d43285d0aa1341e83505788f0de13c15a8b4d692d15a0a3945a8a512a2143a862d85acb51572ac554a494828e3d0788f016e2d45a0a91502985287c0f61e83c0670cc1942e05b0b41642c0570ac1541f03c06c0d01883005a0800f81e03806c0d0190260440800f)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x709611c2150241c21814c0d512a048282504206244484891051823004888610a1882504808e0c0158250480680c8160280380680c), 2)
def d1_0 : Data := ⟨![[(8, 3), (5, 4), (6, 7), (3, 0), (1, 1)], [(4, 7), (0, 1), (8, 5), (7, 6), (6, 3)], [(8, 6), (3, 7), (7, 0), (5, 1), (2, 3)], [(4, 6), (2, 8), (6, 5), (5, 7), (7, 1)]], ![[[258], [72, 258]], [], [[12], [12, 257]], [[192], [33, 192], [48, 192]]]⟩
def k1_0 : Cache := ![(recBits% 11 0xda4b4768a9652aa5343686509a0f419e23c3782f016a2d35a4b456828d518a2d44a8850ea14b61692d0560ab954292520a31451e83cc790b816e2d85a0a915029c5287c0f41e0340660ca1902e85c0b61682c8580ae1582a83e07a0f01a0330640c41782e0420800f81e03a0700d81a0320480800f),(recBits% 11 0x1b4968ed0da0a594ae94d28a1d43685d0aa1342282bc2782f016a2d25a2a3145a8a512a1d4296a2d25a0ab9562aa550a414728a3cc790f11702dc5b0b51682a4538a50f81ec3d0790d019c330650bc1742d8590b015c2003f07c0f01b0350680cc1903005e0b41102003e0780e81c03204c09011),(recBits% 11 0x6d25a2b434b295d2aa1d4368650ba13422833c4786f05e02d45a6b456828d516a2944a8850ca14b616b2d455cab1552a8524a414728c514790f11e02d85a8b415229c5307c0f61e83c0670ca1902f05d0b816c2d0590b015c2b05507c0f01b0350680c81802f05a0841001f03806c0d0190260480880f),(recBits% 11 0xda4b456829652ba554a69450ea1b43285d0aa1342283d06a0af0de02d35a4b4546a8c516a294428750ca14b616b2d2560ab954292520a31451e83c8788b816c2d0548a714c1f03d87a0f21a0338660bc1742d8590b015c1f83e0780d81a8340640c41802f05c0b4110210400740e0190260440800f)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x384ea0d4090520611421841021512a048282904a04314624c41222244408310518021c29051094118228440600a4140250320580700c), 0)
def d2_0 : Data := ⟨![[(7, 3), (6, 8), (2, 7), (5, 4), (8, 5)], [(1, 8), (3, 6), (5, 3), (4, 5), (6, 2)], [(7, 4), (0, 3), (4, 8), (8, 2), (6, 1)], [(5, 2), (7, 7), (2, 3), (8, 4), (3, 8)]], ![[[68]], [[10], [10, 68], [10, 144]], [[129], [144], [65, 144]], [[264], [6, 264]]]⟩
def k2_0 : Cache := ![(recBits% 11 0xda2b4368295d29a514368650ba1542283d06a0af11e1bc25a8b4d692d151ca354628b512a2143a862d85a8b41572a8524a414728a3d0790f11e02e05a8b415229c5287c0f61e83c8780d019c328640bc1702d85a0b21602b0550800fc1e83c06c0d41a0330620c01782e05a0881081f03c0740d0190240440800f),(recBits% 11 0x3692d1da0a594ae95528a1d4368650ba1342283d06a0af0de13c1780b4968ad051ca3546289510a1d432852d65a8b41562aa550a414728a3d0788f01702dc5a8b41522a05307c0f41e0340660c81782e05b0b215c2b0550800fc1f03c06c0d41802f05a0841001f03a0700d81a03204c08810),(recBits% 11 0x6d25a2b436829652aa534a28650ba1542683d05786f09e0ad45a2a3946a8c516a214396b2d45a4ab9562aa550a414728a3cc788f01702dc5b0b51682a4540a50f81ec3c8780d019c328640bc1742d8590b01541f83e07a0f01b0350680c81882f05a0881001f03c0740e01b0260480880f),(recBits% 11 0x6d25a2b434aa9450ea1942e85509a0f41a82bc4786f09e02d45a6b494728d518a2944a8850ea14b51692d0560ab9552a8524a414728c5147a0f31e43c45c0b716a2a0538a60f61e83c8780d019c328640bc1702d85a0b21602b85507e0f41e0350660c81802f05c0881081f03a0680c8130240440800f)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x708e10a8520210c0a81101a02b015469092020a41281891121226418820c21823004909010a1802905109211c1902a0520a00c01602a0500680c), 2)
def d3_0 : Data := ⟨![[(6, 3), (2, 0), (7, 1), (3, 5), (8, 7)], [(6, 1), (8, 0), (5, 6), (7, 7), (3, 3)], [(1, 8), (4, 3), (6, 7), (7, 0), (5, 4)], [(0, 1), (1, 4), (4, 0), (8, 8), (5, 3)]], ![[], [[72], [288], [10, 288]], [[48], [48, 130]], [[3], [17], [288]]]⟩
def k3_0 : Cache := ![(recBits% 11 0x1b47686d052aa534a28650ba1542283d06a0af11e1bc15a8b456828e51aa2d45289510a194296c2d45a4ac1572ac524a39461e63c8788f01702d85a0a915029c530a50f81e43c0680ce1983205e0ba1702d85a0b21602b8560aa1001f03c0680cc1903105e0b41102103c0700d81902604808810),(recBits% 11 0x6d25a3a574aa9450ea1b43285509a11415e23c2782b51692d15a0a3945a8a512a1d432852d65a4ac1572ac554a494828e5187a0f11e02e05b8b51682a4540a614a1ec3d0790d019c328640bc1742e05b0b41642c0570ac1541f83e07a0f01a0330640c01782d0440841001f03a06c0d0190240440800f),(recBits% 11 0x368ed15a1b414b295d2aa534a28750da1942e84d08a0f41a82bc4782f016a2d25a0a394628b50ea194296c2d65a4b41582ae554a494828c514798f016e2d85a8b415029c530a50f81ec3d0780d019c330640bc1742e0590b015c1f83e07a0f01b0350660c41782e05a0881082003e0740e01a03204c09011),(recBits% 11 0x368ad0d2ca554a69450ea1942a84d07a0cf11e1bc2782f016a2d35a2b414728d518a2944a8850e5b0b596a2d25a0ac1562aa550a494828e518798f11e02dc5b0b51682a0538a60f81ec3c8680ce1943205e0ba1682c8560800fc1f03c06c0d41a0320620c0170220420800e81c03606809011)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B0

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B4
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [98, 168, 336, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z4 : ℕ × Shade := ((recBits% 11 0x384b08d419032021142080ec05802a048682903205408628c498824444c831041843004908610a1442804808c0c4158250480680c00d), 3)
def d4_0 : Data := ⟨![[(8, 1), (7, 2), (3, 7), (6, 0), (1, 6)], [(8, 7), (5, 8), (4, 6), (7, 0), (2, 1)], [(0, 1), (8, 4), (5, 0), (4, 7), (6, 6)], [(6, 1), (5, 2), (2, 7), (3, 6), (7, 5)]], ![[[258], [12, 258], [129, 258]], [[144]], [[17], [33]], [[12], [12, 65]]]⟩
def k4_0 : Cache := ![(recBits% 11 0x1b4968ed15a1a594ae94d0ca1742684507a0cf11e13c05a8b4d692d051aa3145289510a14b61692d0560ab1552a8524a394628a3d0798f21e23c05c0b716c2d45a0a814e2985287c0f21e0340670cc1943205d0b816c2c8580ae1582a84007e0f01a8330640c41802e05a0841001f03c0740d81a0320480880f),(recBits% 11 0x6d25a3b454b295d2aa5343a8650ba1342283bc4784f05e02d45a0a394628b514a2543a862d85acb51692d055cab154292520a394628a3d0798f016e2d85a0a91502943e0790f019c328640ba16c2d0590b01582a83f07c0f41e03606a0d0190310600bc1702d0420800f81e0360680c8130240440800f),(recBits% 11 0x1b4968ed052ca574aa9450ea1b42a84d08a0ef0de13c1780b51692d15a0a3946a8c514a2543a862d65a8b41572ac554aa14828e5187a0f11e02e05b8b41502983e0790f01a0330650c81782e05b0b215c2003f07c0f41e03606a0d0198320620c01782e0440841001f03c0740e01a02604808810),(recBits% 11 0x3692d1da2b414aa94d28a1d4368650ba1542684507a0d415e1bc2782b4d692d15a0a354628b514a21432852d85a8b49582ae554a414728c3cc790f01702dc5a0a914e2943e07a0f21e0340670ca1902f05d0b816c2c8580ae1582a8400780d81a0330640c41782e05a0840f81e03a0700d0190260480880f)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x709610a85506a0422843026044065449052020940c814c518924448089105186240428840a2128240440620c0140270360380680c), 0)
def d5_0 : Data := ⟨![[(7, 8), (5, 7), (3, 2), (2, 6), (0, 5)], [(2, 7), (8, 2), (7, 1), (6, 3), (4, 6)], [(5, 5), (7, 7), (6, 8), (8, 1), (4, 4)], [(6, 1), (5, 2), (8, 8), (1, 4), (3, 7)]], ![[[9], [129], [9, 36]], [[20], [144]], [[48]], [[10], [10, 48]]]⟩
def k5_0 : Cache := ![(recBits% 11 0xda4b4768ad052ca534a28750da1942e85508a0f41a82bc4786f09e0ad45a6b4968a8e51aa2d43a862d65a4b41582ac554aa14828c5147a0f31e42e05b0b415029c5287c0f61e43c0680ca1902e85c0b61682c0570ac1542003d0780d81a8330640c01702204007c0d81a0320480880f),(recBits% 11 0x3692d1da2b414ae95528a1d43285509a1141e82bc4782f0168ad051ca354528850ca14b616a2d25a0ac1562aa524a39451e63c8788f01702dc5a8a914e2985287b0f41e43c0670cc1742e05b0b41602b0550800f81e83606a0cc190310600bc1702d0440841001f03a0700d81a02604808810),(recBits% 11 0x3692d15a1a594aa94d28a1d43285d0aa0f41a82bc4786f0169ad25a0a3946a8c514a254428750a5b0b59692ae554aa149290518a28f31e22e05b0b51522a0538a60f61e83c8780ce198328640ba1702d8570ac1542003f07c0f41e0360680cc190310600b81682204207c0f01d03806c0d0190260480880f),(recBits% 11 0x1b4968ed052ba534a28750ba1542683505788f0de13c15a8b4d692d15a0a394628a512a2143a8650a5acb51692b0558aa94929051c7a0f31e02e05b8b61522a0538a50f61e83c8780d019c330640bc1702d85a0b21602b85607e0f81e83c0680cc1802e05a0880f81e03a0700d81a0320440800f)]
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
def z6 : ℕ × Shade := ((recBits% 11 0x709d42a832064042284308205408808c095024148082904a0840a48490112220418829041862484889010c2142884808c1101902904e0640c00e), 3)
def d6_0 : Data := ⟨![[(3, 5), (4, 7), (6, 8), (1, 6), (5, 4)], [(7, 0), (8, 4), (6, 2), (5, 5), (3, 6)], [(7, 5), (1, 8), (2, 6), (8, 2), (6, 1)], [(4, 4), (7, 6), (8, 0), (2, 1), (5, 2)]], ![[[48], [10, 48], [48, 258]], [[192], [33, 192]], [[68], [258], [10, 68]], [[20]]]⟩
def k6_0 : Cache := ![(recBits% 11 0xda3b45686d052ca574aa8750ca1742684507a0d415e1bc1780b5169ad25a0a394628a512a2143a8650a5b0b59692b055caa949290514798f016e2d85a0a714c2943e07b0f41a0338660c81782e05a0b21602b83f07c0f41b0340660c41802e0440800f81e03a0700d81a0320440800f),(recBits% 11 0x6d25a2b414ae95528a1d43285509a1141e82bc4786b5169ad25a2a3946a8c516a25442862d65a4b41582aa550a494828c5147a0f21e23c05c0b616a2d0538a614a1ec3d0790d019c328640bc1742e05b0b41642b8560aa0fc1f03c06a0cc1903005e0b8168220420800f81e03a0700d81a0260480880f),(recBits% 11 0xda4b45686d052ca554a69450ea1941e83505786f09e0ad45a6b4968a8e51aa3144a8750c5acb51692d055caa94828e518a28f41e63c8780b816e2d45a0a91502985287c0f61e83c8780d01943205d0b81682c8580ae1582003f07a0f01b0340640c41802f05a0881081e03a0700d0190260480880f),(recBits% 11 0xda3b436829652ba534a28750da1742a84d06a0af11e1bc25a8b4d6928e51aa314528850ea14b616b2d45a4b41582ac554aa14929051ca31451e63c8788b616a2d0540a714a1f03d8790cc1942f05c0b61642c0570ac1001f03d06a0d0198320620c01782e05a0881001f03c0740d01902604808810)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x1c21506a048290302a04c0880d01151a42414821029882444808911120e308608c012424043061096118228320540a4128240320580a814), 0)
def d7_0 : Data := ⟨![[(7, 3), (8, 2), (3, 7), (6, 4), (4, 1)], [(2, 3), (8, 8), (5, 2), (3, 1), (7, 6)], [(0, 1), (7, 7), (1, 4), (5, 3), (6, 2)], [(1, 3), (6, 7), (8, 4), (2, 8), (4, 5)]], ![[[24], [144], [144, 258]], [[288], [9, 288], [12, 288]], [[33], [129]], [[18], [258], [36, 258]]]⟩
def k7_0 : Cache := ![(recBits% 11 0x6d25a3b456829652ba5143a86d0aa1342283d05788f09e0ad25a2a3946a8c516a25442872d85a4b41582ac554aa14928e518a28f31e23c05c0b716c2d45a0a914e2985287b0f019c330650c81742e05b0b41602b8560aa1001e83c06c0d4198320620c0170220420800f01d0380680c8130240440800f),(recBits% 11 0x6d1da0a594aa9450ea1b43285509a1141e82bc3784f05e02d35a4b456828d518a2d4528850ca14b616a2d25a0ab9562aa524a414728a3d0798f11e02e05b8b51522a0530a50f81e43c0680ce1983285e0ba1702d0580ae1582a84007c0f41a0330640c41782e0440840f81d03806c0d0130240440800f),(recBits% 11 0x1b4968ad0da0a594ae95529a5143a86d0aa1342283d06786f09e02d45a6b414728d514a214396b2d45a4b41572ac554aa14828e5187a0f21e02e05b0b51682a45307b0f41e43c0680ce198328640bc1742d85a0b21602b8560800fc1e83c06c0d4198320620bc1702103e0780e81c03604c09010),(recBits% 11 0xda4b47686d052ca574a69450ea1b42283505788f0de13c05a6b456828d518a2d44a8850ea194296b2d45a0ac1562a8524a39451e63c8780b616a2d0548a814c2943d87a0f21e0330650c81702d8580ae1582a84007a0f01b0350680cc1883005e0b81102003e0740d81902604808810)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B4

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B8
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [98, 168, 336, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z8 : ℕ × Shade := ((recBits% 11 0x1c2350aa042184102203405808a89212414128210398b2424488290418230049091120218420620c21802804908c0c8188240340600700d), 0)
def d8_0 : Data := ⟨![[(1, 7), (2, 8), (7, 5), (8, 6), (6, 1)], [(1, 4), (7, 7), (5, 6), (3, 8), (0, 2)], [(6, 7), (8, 8), (5, 1), (2, 3), (3, 5)], [(6, 6), (4, 8), (8, 4), (5, 2), (7, 1)]], ![[[6], [258], [129, 258]], [[3], [129], [3, 24]], [[36], [264], [36, 264]], [[144]]]⟩
def k8_0 : Cache := ![(recBits% 11 0x1b4968ad0da0a594aa94d28a1942e84d07a0cf0de0bc05a8b456828e51aa2d44a8850a5acb51692d055cab15429051ca31451e83cc790f11e02e05b8b61522a0530a50f81ec3d0790ce1983205e0ba1702d8590b015c2b0550800f81e03606a0d01983005e0b8168220420740e01b03204c08810),(recBits% 11 0xda4b47686d052ca554a69450ea1b43285d08a0f415e23c3784f016a2d35a0a3946a8c50ea14b51692d0560ab9562aa520a394628a3d0798f11e02e05b8b41502985287c0f41e0340670cc1943205d0b816c2c0570ac1001e83c06c0d01982f05c0b41102104007c0e01b03406409010),(recBits% 11 0x3692d1da0a554a28750da1542684507788f0de13c15a8b4d692d15a0a394628b514a254428750a5acb51692b0558aa94928e5187a0f11e02e05a8a814c2943d87a0f21a0328640bc1742e05b0b41642c0570ac1541f03d0780d41a0330640c01702d04007c0f01d0360680c8130240440800f),(recBits% 11 0x3692d0da0a594ae94d28a1b42e85509a1141a82bc3784f0569ad251aa3145a8a510a1d4296c2d45a4ac1572aa524a414728c3d0790f01702d85a8b415229c530a50f81ec3d0780ce1983205e0b81682c8580aa1001f83e07a0d81a8340660c81802f05c0b41102104007c0f01d03806c0d01902604808810)]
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
def z9 : ℕ × Shade := ((recBits% 11 0xe11c2150240c2284302a034046049092020940c814c5922240414610c1180248488860c41442504908e0c0150290500941201a0300580a814), 2)
def d9_0 : Data := ⟨![[(5, 3), (0, 1), (2, 4), (7, 7), (8, 8)], [(2, 8), (6, 6), (1, 3), (7, 1), (8, 7)], [(5, 5), (1, 1), (6, 3), (3, 8), (4, 0)], [(8, 0), (7, 8), (5, 1), (4, 3), (6, 7)]], ![[[5], [33]], [], [[72], [3, 72], [18, 72]], [[48]]]⟩
def k9_0 : Cache := ![(recBits% 11 0x1b4768ad0d2ba554a69450da1742a84507a0af11e0bc05a8b4968ad051ca3145a8a512a1d4296c2d65a8b49682b055caa954292520a39451e83c8788b816e2d4548a80f81ec3c8780d019c328640bc1742e05b0b41602b8550800fc1e0360680cc190310600bc1102103e0780e8190260480880f),(recBits% 11 0x6d1da2b4368295d2aa5143685d0aa1141e83505788f09e02d45a4b456828e516a2944a8750a5b0b596a2d0560ab956292520a39451e63c8788f01702dc5b0a915029c530a50f81ec3d0790f01a0338660ca1782e85a0b21602b8560800f81e8350660c81883005c0b41102103e0700d81a0260480800f),(recBits% 11 0xda4b4768ad0d2ca554a69450ea1b43285509a1141e833c4786f05e02d35a4b454728d518a2944a8850ea194296c2d255caa954292520a31451e63c8788b816e2d85a8a915029c5307a0f21e0338660ca1902e85c0b415c2b0550800f81e0360680c81882e05a0881082003a0700d81a0320480880f),(recBits% 11 0x6d25a3b434b295d2aa5343a86d0ca1742684507a0cf0de13c05a8b496828e51aa3145289510a1d4296b2d45a4b41572ac554a414728c514788f01702dc5a8b41522a0530a50f81e83c8780d0198328640bc1702d85a0b215c2a84007e0f41e0350680cc1903105e0b8168220420800f81e03806c0d01902604808810)]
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
def z10 : ℕ × Shade := ((recBits% 11 0x1c232064042381501a02b02602c0151240416819021882424808911120c30860092122240438620c218029849090114190300540a4120150280380680c), 3)
def d10_0 : Data := ⟨![[(8, 1), (5, 2), (2, 4), (3, 0), (7, 6)], [(6, 2), (5, 6), (1, 5), (8, 7), (0, 0)], [(6, 8), (4, 6), (1, 2), (8, 5), (5, 0)], [(6, 5), (2, 1), (7, 0), (3, 2), (4, 4)]], ![[], [[3], [257], [3, 68]], [[48], [48, 130]], [[12], [144], [12, 144]]]⟩
def k10_0 : Cache := ![(recBits% 11 0x3692d1da2a594aa94d0ea1b42e84507a0cf0de13c1780b4d692d151aa3145a8a510a1d432852d85a8b49682ae554aa149290518a28f41e63c8780b816e2d0548a814e2943e07a0f21e0340670ca1902f05d0b816c2d0590b015c2a84007a0f01a0330640c41782e04407c0f01d0380680c8130240440800f),(recBits% 11 0x6d25a2b414b295529a5143a85d0aa0f415e23c2782b5169ad25a2b414728d516a294428650a5b0b596a2d2560ab95629051ca30f41e63c05c0b61682a0538a50f81e83c8780d019c330650c81782e85b0b41602b8560800fc1e83c06c0d41903005e0b81682103e0780e01b0340640800f),(recBits% 11 0x1b45686d052ca554a68750ba1542683d05788f0de13c15a8b4d692d051ca3545a8950ea194296c2d65a8b49582ae558a494828e518790f016e2d85a8b415029c5307c0f61e83c0680ce1982f05d0b41642c0550800f81e83c06c0d4190310600bc1702d04207c0f01d03806c0d0190260480800f),(recBits% 11 0xda4b4768ad0da0a594aa94d28a1b43285d0aa1342283d06a0af11e1bc15a6b414728d516a2944a8850c5b0b51692b055cab14828e518798f21e22e05b8b61682a4540a714c2943d0790f019c330640ba1702d85a0ae1582a84007c0d81a0330640c41782d0440840f01d03806c0c8130240440800f)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x709611a8720a1142184102602302602c0150aa048282904188244480830c21822484808610a210300510a01282304406409c0d0190300540700d), 4)
def d11_0 : Data := ⟨![[(5, 2), (3, 6), (6, 3), (1, 8), (4, 7)], [(7, 8), (5, 0), (0, 3), (6, 6), (8, 5)], [(6, 2), (1, 3), (2, 1), (5, 8), (8, 0)], [(4, 0), (2, 8), (3, 2), (8, 3), (7, 1)]], ![[[48]], [[129], [72, 129]], [[68], [258], [36, 258]], [[20], [24], [144]]]⟩
def k11_0 : Cache := ![(recBits% 11 0x3692d1da2b434ae95528a1d43285d09a1141e83505786f05e02d35a4b454728c516a2944a8850ea194296c2d65a0ac1572aa550a494828c514798f21702dc5b0b515029c5307b0f41e0338650c81702d85a0b015c2b0550800fc1f03c06c0d01903105e0b41001f03c0740e01b03404c0880f),(recBits% 11 0xda3b4568295d2aa534a286d0ca1742a84506a0af11e13c15a8b4d692d151aa3145a895105a8b49682b0558aa14928c5147a0f21e02dc5b0b41522a05287c0f61e83c8780d019c328640bc1742e05b0b41602b0550800fc1f03d0780d81a8340640c41802e0440841001f03c0740e01a03204c0800f),(recBits% 11 0x6d15a1b414ae95529a5143686508a0d415e23c3784f056a2d35a4b454728d518a294428750ca14b616b2d45a4ab955292520a39461e83c8788f01702d45a0a914e2985287c0f61e43c0680ce1902f05d0b81682c8580ae1582a84007e0f41e0350680c81882f05c0b41102103c0740e01a0260480880f),(recBits% 11 0x1b4968ad0da0a594a69450ea1742a83d06a0af0de13c1780b4d68a8d518a2d4528850ea18b616b2d25a0ac1572ac524a414728c5147a0f31e43c45c0b716c2d0548a814e2985287b0f21a03305e0ba1702d8590b015c2b04007e0f01b0350660c41802d0440841001e03a0700c8130240440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B8

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B12
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [98, 168, 336, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z12 : ℕ × Shade := ((recBits% 11 0x384ea154084508604c04542a8121241414814c5189310484881061842484888610818c290510a0124240320500981282402a0500700d), 0)
def d12_0 : Data := ⟨![[(5, 1), (1, 5), (6, 6), (0, 8), (7, 7)], [(4, 2), (6, 3), (5, 8), (2, 5), (8, 4)], [(3, 5), (8, 7), (2, 2), (7, 1), (1, 8)], [(6, 8), (7, 5), (8, 3), (4, 1), (5, 2)]], ![[[3], [33], [33, 144]], [[48], [5, 48], [48, 68]], [[10], [258], [10, 20]], []]⟩
def k12_0 : Cache := ![(recBits% 11 0x3692d1da2b434b295d29a5143a86d0ca1542683d06786f05e02d35a2b4146a8c514a1d432852d85acb49682b055caa94928c5147a0f31e43c45c0b716a2a45387c0f41e43c0670cc1943205e0ba1702d0590ae1582a84007e0f81e83c06c0d41a02f05c0b4110210400780e81b0340640980f),(recBits% 11 0xda3b4368295d2aa534a286d0ca1742283d06a0af11e1bc2780b5169ad25a2a354628b514a254428750c5b0b596a2b0558aa14828e514798f11702d45a0a914c2943e07b0f21a0330650bc1742e0590b015c2b03e07a0f01b0350680cc190310600bc1702d0440800f81e03a06c0c8130240440800f),(recBits% 11 0x1b4968ed15a0a594ae9550da1542683d05788f09e0bc05a8b4968ad0518a2d4528950ca14b616b2d2560aa954292520a394628a3d0798f21e23c05c0b716a2d0548a814e2983d87a0f21a0338640ba1702d85a0b21602b8560aa1001f83d0680cc1883005e0840f81e03a0700d0190240440800f),(recBits% 11 0x1b47686d052ca574a69450da1742a84d06a0af11e1bc25a8b496828e51aa314528850ea14b596a2d2560ab155292520a39461e43c4780b716c2d45a0a814e2943e07a0f21a0330650c81782d85a0b215c2b0550800fc1f03d0780d81a0330640c41802f05c0b41102104007c0f01d0380680c8130240440800f)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x1a8320211c09811019802a25409052020a40e628c49222244448810520824843085108188308600a01282404608a0c41802804a06c0b014), 1)
def d13_0 : Data := ⟨![[(8, 6), (4, 4), (6, 0), (1, 7), (5, 2)], [(7, 2), (8, 7), (2, 6), (5, 3), (6, 8)], [(4, 8), (7, 6), (8, 5), (2, 2), (3, 0)], [(6, 5), (5, 8), (3, 6), (7, 7), (1, 2)]], ![[[48], [48, 258]], [[68], [68, 144]], [[264]], []]⟩
def k13_0 : Cache := ![(recBits% 11 0xda3b456869652ba554a68750ca1742684507788f0de0bc05a8b4d692d051ca3145289510a1d432852d85acb41582aa550a494828c514798f016e2d85a0a714c2943e07a0f01a0338660c81782e05a0b21602b84007e0f81e83c06c0d0198320600bc1702d0440800f81e03a0700d81a03204c0800f),(recBits% 11 0x6d25a2b414ae95528a1d43285509a1141e82bc3784f056a2d25a2a3946a8c516a2143a862d65a8b49682ae550a394628a3d0790f11e02e05a8b415229c5287c0f61e83c0680ce1943205e0ba1702d85a0b21602b0550800f41e03606a0d0198320620c01782e04207c0f01d0380680c8130240440800f),(recBits% 11 0xda4b47686d052ba5343a86d0ba1542684506a0af11e1bc2780b5169ad251ca354628a512a214396b2d45a4b41582ac554aa14929051ca31451e63c8788b816c2d45a0a915029c530a50f61e83c8680cc1942f05d0b61642c05707c0f41e0350680cc1902f05c0b41102003e0740d0190240440800f),(recBits% 11 0x6d25a3b456829652ba514368650ba1542684507a0d415e23c2782b51692d15a0a3145a8a512a1d4296c2d65a4ac1562aa524a414728c3d0798f21e02e05b8b61682a4538a50f81e43c0680ce198328640ba1702d8590b01582a84007e0f41e0350660c81802e05a0841001e03a0700d81a0240440800f)]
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
def z14 : ℕ × Shade := ((recBits% 11 0x350641c2281502604405808c05802a048482d03205408628c41222424808990620a308608c0124214308600a4144230440620a8148270320600a00e), 3)
def d14_0 : Data := ⟨![[(7, 2), (3, 0), (6, 4), (2, 5), (1, 1)], [(8, 1), (4, 8), (5, 6), (6, 0), (3, 5)], [(8, 5), (5, 0), (1, 2), (4, 1), (7, 6)], [(6, 1), (7, 5), (2, 7), (8, 6), (0, 0)]], ![[[12], [3, 12]], [[288], [72, 288]], [[18]], [[5], [65], [129]]]⟩
def k14_0 : Cache := ![(recBits% 11 0xda4b4768ad0da0a594ae9450da1942e85509a1141e83505788f0de0ad45a6b4546a8c516a254428750c5b0b59682b0554aa149290518a28f41e63c8788f01702d45a0a915029c5307c0f61e83c0680cc1943205d0b81682c8570ac1542003e06a0d0190310600bc1682003e0780d81a0320480800f),(recBits% 11 0x6d25a3a574aa94d0ea1b43285d09a1141e833c4784f05e02d45a6b496828e51aa3145289510a1d432852d45a4b41582ac550a494628a3d0798f01702dc5a8b41522a0530a50f61e83c0680ce1902f05c0b41602b85507e0f81e83c06a0cc1903005e0b41102104007c0f01d03806c0d0130240440800f),(recBits% 11 0x1b4968ed152ca574aa94d0ea1b42e84d08a0f419e1bc2782f01692d15a0a3545a8a510a1d432852d85acb51692d0560ab9562aa550a414728c5147a0f21e02e05b8b61682a4540a50f81e83c8780cc1943205e0b41642b8560800fc1e83c06a0cc190310600bc1702d0440840f81e03a06c0d0190260480800f),(recBits% 11 0x1b4968ad0da0a594aa94d28a1d42e85507a0d415e23c3784b5169ad25a0a3946a8c514a214296c2d65a4ac1572aa51ca30f41e63c4780b816e2d45a0a814e2985287c0f61e83c8780d01943205d0b816c2d0580ae1542003f07a0f01b0340660c81802f05c0b41102103e0780e01a0240440800f)]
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
def z15 : ℕ × Shade := ((recBits% 11 0x1c2350aa0c8190108a1040b80d0160230354490104a08314624c41212404488310418224c42063094120228440640c4180250300580a80e), 3)
def d15_0 : Data := ⟨![[(8, 4), (6, 0), (5, 6), (0, 8), (3, 1)], [(2, 5), (3, 6), (7, 7), (5, 0), (4, 4)], [(8, 1), (4, 7), (1, 6), (7, 5), (6, 2)], [(5, 5), (7, 6), (8, 0), (1, 2), (6, 1)]], ![[[33], [33, 68]], [[12], [20], [12, 48]], [[18], [144]], []]⟩
def k15_0 : Cache := ![(recBits% 11 0xda4b4768695d2aa5343a8650ba1341e833c4784f0169ad25a2b414728d518a2d4528950ea14b596a2d0560ab95629251ca28f41e63c4780b816a2d0530a50f41e43c0680ce1983205e0ba1702d85a0b215c2b05507e0f81e83c06a0d01902f05c0b41082003e0780e81a03204c08810),(recBits% 11 0x3692d15a1b414b295d2aa1d4368650ba1542684506a0af11e1bc1780b4d68ad051ca3545a8a512a194296c2d65a8b41572ac554a494828e518790f11e02e05b0b515229c530a50f61e83c0660ca1742e05b0b015c2b0550800fc1b0340640c41802f05a0881082003e0740e01b0240440800f),(recBits% 11 0xda4b4768ad0d2ca554a68750da1742684507784f05e02d45a4a3945a8a512a1d432852d65a8b49682ae558aa95428e518a28f31e43c05c0b716c2d45a0a915029c5307c0f61e83c0680ce1983205e0b41642c0570aa1001f83e0780d81a8330640c01782e05a0881081f03a0700d0190260480800f),(recBits% 11 0x6d25a3b434b295d29a1d42e85509a1141a82bc3784f0169ad25a0a394628a512a214296b2d45a4b41572ac554aa14828e5187a0f21e22e05b8b616a2a0538a60f81ec3d0790f01a0338650c81782e05b0b21602b8560aa1001f83e07a0f01b0330640c41782e05a0800f81e03a0700d8190260440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B12
