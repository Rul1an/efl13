module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B32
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

def z32 : ℕ × Shade := ((recBits% 11 0x1c2584708541a8120a40c2284101151a4248282102a043144889091120c4106088610a21030052094120188300540a4140260360580a80d), 0)
def d32_0 : Data := ⟨![[(4, 7), (2, 5), (8, 8), (7, 2), (5, 1)], [(8, 4), (4, 8), (2, 1), (1, 3), (6, 7)], [(7, 4), (5, 5), (8, 2), (6, 1), (0, 8)], [(6, 8), (5, 3), (3, 2), (7, 5), (1, 6)]], ![[[48], [6, 48], [48, 264]], [[6], [20], [10, 20]], [[65], [257]], [[72], [72, 129]]]⟩
def k32_0 : Cache := ![(recBits% 11 0x1b47686d052ca574a28750da1742a84506a0af11e13c1780b51692d1518a2d4528950ea194296c2d65a8b49682b0558aa14929051ca28f21e22dc5b0b415029c5307b0f41e4340670cc1782e85c0b21602b8560800fc1f03c06c0d41a0330620c01782e05a0881081e03a0700d8190260440800f),(recBits% 11 0x1b4968ed15a1a594ae95529a1d43285d09a11419e1bc2782f016a2d35a4b414728b514a2543a8650a5acb51692d055caa95429051ca31451e83cc790f01702dc5a8b415029c530a50f81ec3c0680ce1782e05a0b21602b8550800f41e0340660c81883005e0b81101e03a0700d0190260440800f),(recBits% 11 0x1b4968ed052ca574a28750da1742a83505788f09e0ad45a6b4968a8e518a2d4428750c5b0b51692d0560aa95428e5147a0f31e02e05b8b61682a0538a50f81e83c8780d019c330650bc1742e05a0b015c2b0550800fc1f03d0780d81a8340660c81802f05c0841001f03c0700d81a0320480800f),(recBits% 11 0x368ed15a0a594a69450da1942e85509a1141e83505788f09e0ad25a2b414628b514a2543a852d65a4ac1572aa524a39461e83cc780b816e2d85a0a915029c5287c0f61e43c0680ce198328640b816c2d0590b015c2b0550800fc1e0350660c81883005c0b41082003e0700d81a0320480800f)]
theorem table32_0 : correct roots z32.1 d32_0 k32_0 = true := by decide +kernel
theorem single32_0 : fast roots z32.1 z32.2 d32_0 k32_0 1 = true := by decide +kernel
def q32_0 := quick z32.1 z32.2 d32_0 k32_0 2
theorem step32_0_0 : (pairRows.take 40).all q32_0 = true := by decide +kernel
theorem step32_0_1 : ((pairRows.drop 40).take 40).all q32_0 = true := by decide +kernel
theorem step32_0_2 : (((pairRows.drop 40).drop 40).take 40).all q32_0 = true := by decide +kernel
theorem step32_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q32_0 = true := by decide +kernel
theorem double32_0 : fast roots z32.1 z32.2 d32_0 k32_0 2 = true := by
  change pairRows.all q32_0 = true
  apply joinRows 40 step32_0_0
  apply joinRows 40 step32_0_1
  apply joinRows 40 step32_0_2
  exact step32_0_3
theorem checked32_0 : check roots z32.1 z32.2 d32_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table32_0 single32_0 double32_0
theorem pass32 : certify roots z32.1 z32.2 d32_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked32_0,Bool.and_self]
  · decide +kernel
theorem ready32 : ready (base roots) (OddTwo.Small.colour z32.1) z32.2 := word lab tri pass32
def z33 : ℕ × Shade := ((recBits% 11 0x1c2584708541a8108a04c06808c09802a254290d04205316484830c2124240420620c21802884a0900c01381a02c0540680c), 0)
def d33_0 : Data := ⟨![[(6, 6), (1, 7), (2, 3), (4, 1), (8, 8)], [(2, 8), (0, 7), (8, 6), (5, 2), (7, 3)], [(5, 3), (8, 1), (3, 5), (6, 7), (4, 6)], [(6, 1), (3, 3), (7, 4), (1, 6), (5, 7)]], ![[], [[5], [129]], [[24], [24, 33]], [[130], [24, 130]]]⟩
def k33_0 : Cache := ![(recBits% 11 0x6d1da2b4368295d2aa534a286d0ca1542283d06a0af11e1bc2782b4968ad051ca3145289510a1d432852d85acb51692b055caa94929051ca30f41e43c4780b816e2d45a0a914e2985287c0f41e0340650c81782e05a0b215c2b0550800f41e03606a0d01903005e0b8168220420780e81c03404c0900f),(recBits% 11 0xda4b436829652ba534a28750ba1542684505786f09e0bc05a6b4968a8d518a2d4528750a5b0b51692d0560ab9562aa524a414728a3d0790f11e02e05b0b515229c5287c0f61e83c0680cc1942f05d0b816c2d0590b015c2a84007e0f81e83606a0d0198320620c0178220420800f81d0380480880f),(recBits% 11 0x6d25a3b454b295d28a1d4368650aa1342282bc4782f0169ad25a2b414728d518a2944a8850ea194296c2d25a0ac1562aa550a494728c514798f21e22e05b8b51522a0538790f019c330650c81742d85a0b015c2b0550800fc1e03606a0cc190310600b8168220420800f81e03806c0d01902604808810),(recBits% 11 0x6d1da2b436829652ba5143a8650ba1542684507a0d415e23c3782b5169ad15a0a3945a89510a194296c2d65a8ac1572ac554a494828c3cc788f016e2d85a8b415029c5307b0f41e0340670cc1943205e0b816c2d0590b015c2b0550800fc1f0360680c81883005e0b41101f03c0740d81a03204c0880f)]
theorem table33_0 : correct roots z33.1 d33_0 k33_0 = true := by decide +kernel
theorem single33_0 : fast roots z33.1 z33.2 d33_0 k33_0 1 = true := by decide +kernel
def q33_0 := quick z33.1 z33.2 d33_0 k33_0 2
theorem step33_0_0 : (pairRows.take 40).all q33_0 = true := by decide +kernel
theorem step33_0_1 : ((pairRows.drop 40).take 40).all q33_0 = true := by decide +kernel
theorem step33_0_2 : (((pairRows.drop 40).drop 40).take 40).all q33_0 = true := by decide +kernel
theorem step33_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q33_0 = true := by decide +kernel
theorem double33_0 : fast roots z33.1 z33.2 d33_0 k33_0 2 = true := by
  change pairRows.all q33_0 = true
  apply joinRows 40 step33_0_0
  apply joinRows 40 step33_0_1
  apply joinRows 40 step33_0_2
  exact step33_0_3
theorem checked33_0 : check roots z33.1 z33.2 d33_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table33_0 single33_0 double33_0
theorem pass33 : certify roots z33.1 z33.2 d33_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked33_0,Bool.and_self]
  · decide +kernel
theorem ready33 : ready (base roots) (OddTwo.Small.colour z33.1) z33.2 := word lab tri pass33
def z34 : ℕ × Shade := ((recBits% 11 0x1a8120610c2081501a02b01600a8950a42416814c518931048489107186248480860c4180290510921142203304c094120190300500700c), 2)
def d34_0 : Data := ⟨![[(7, 5), (8, 7), (5, 0), (1, 6), (3, 1)], [(8, 8), (2, 7), (7, 1), (6, 0), (5, 3)], [(4, 7), (8, 5), (1, 1), (6, 6), (0, 0)], [(3, 4), (4, 0), (6, 5), (7, 7), (5, 1)]], ![[[10]], [[192], [12, 192]], [[3], [257], [3, 20]], [[24], [144], [36, 144]]]⟩
def k34_0 : Cache := ![(recBits% 11 0x1b4968ed052ba554a28750ca1542683d05788f0de13c15a8b4d692d151ca3145a89510a1d4316b2d45a4b41582ae558aa954292520a394628a3d0798f11e02e05b8b51522a0530a50f61e83c8680cc1943205e0b816c2d0590b015c2b05507e0f81e83c0660c81802f05a0881001f03c0700d81a03204c08810),(recBits% 11 0x368ed15a1a574aa94d0ea1b43285d09a1141e833c1780b5169ad15a0a3946a8b512a21432852d85a8b49682b0558aa14928e518798f21e22dc5b0b415029c530a50f81ec3d0790f01a0338660c81782e85c0b61682c0570ac1542003f07c0d81a0330640c41802f05a0841001e03a0700c8130240440800f),(recBits% 11 0x1b4968ed15a0a594ae95528a1d43685507a0af11e13c1780b5169ad25a2a3946a8b514a2143a8650a5b0b51692d0560ab1552a851ca31451e83cc790f11702dc5b0b415029c530a50f81ec3d0680cc1942f05d0b61602b8560800fc1f03d0780d4198320600bc1702204207c0f01c0340640900f),(recBits% 11 0x6d1da2b436829652ba554a68750da1942e84d08a0f41a82bc4782f016a2d251ca3145a8a512a1d432852d85acb49582ae554a494828c514798f21e02dc5a8b415029c5307c0f61a0338660c81782e85c0b41642c0570aa1001f83e07a0d81a8340620bc170220420800f81e03806c0d0190260480800f)]
theorem table34_0 : correct roots z34.1 d34_0 k34_0 = true := by decide +kernel
theorem single34_0 : fast roots z34.1 z34.2 d34_0 k34_0 1 = true := by decide +kernel
def q34_0 := quick z34.1 z34.2 d34_0 k34_0 2
theorem step34_0_0 : (pairRows.take 40).all q34_0 = true := by decide +kernel
theorem step34_0_1 : ((pairRows.drop 40).take 40).all q34_0 = true := by decide +kernel
theorem step34_0_2 : (((pairRows.drop 40).drop 40).take 40).all q34_0 = true := by decide +kernel
theorem step34_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q34_0 = true := by decide +kernel
theorem double34_0 : fast roots z34.1 z34.2 d34_0 k34_0 2 = true := by
  change pairRows.all q34_0 = true
  apply joinRows 40 step34_0_0
  apply joinRows 40 step34_0_1
  apply joinRows 40 step34_0_2
  exact step34_0_3
theorem checked34_0 : check roots z34.1 z34.2 d34_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table34_0 single34_0 double34_0
theorem pass34 : certify roots z34.1 z34.2 d34_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked34_0,Bool.and_self]
  · decide +kernel
theorem ready34 : ready (base roots) (OddTwo.Small.colour z34.1) z34.2 := word lab tri pass34
def z35 : ℕ × Shade := ((recBits% 11 0x384ea154184508204c08808c05802a04849010520940a628c498824441c61092122218420630a21402483104a0900d01802c0540a00e), 0)
def d35_0 : Data := ⟨![[(6, 1), (5, 3), (0, 6), (8, 2), (3, 7)], [(7, 7), (6, 5), (1, 1), (5, 2), (8, 4)], [(2, 4), (1, 8), (3, 6), (8, 7), (4, 1)], [(4, 7), (6, 2), (7, 4), (2, 1), (5, 8)]], ![[[9], [257]], [], [[24], [5, 24]], [[48], [12, 48]]]⟩
def k35_0 : Cache := ![(recBits% 11 0x3692d15a0a554a69450ea1942a84d06788f0de12d45a6b4968ad051ca3545a8a512a194296b2d45a4ac1572ac554a494828c3d0798f21e02e05b8b41522a05287b0f41e43c0680ce1983205e0b816c2d0590b01582a83e07a0f01a8340660c81802d0440841001f03c0700d0190260480800f),(recBits% 11 0x6d15a1b414ae95528a1b42e85508a0d415e23c3784b5169ad251ca3545a8950ea18b596a2d0560ab9562a8524a414728a3c8788f01702d85a8b415229c5287c0f61e83c8780d019c330650c81782d85a0b21602b8560aa1001f03d0780d81a8330640c41802f05c0b41102103c0740e01b0340480800f),(recBits% 11 0x3692d15a1b414b294d28a1d43285507a0d415e23c3784f05e02d35a4b456828e51aa2944a8850ea194296c2d65a4ac1572ac554a494828e514798f21e22e05b8b51522a0538a614a1ec3c0670cc1942e85c0b41602b8560aa1001f83d06c0d4190310600b8168220420800e81b03404c09011),(recBits% 11 0x6d1da2b436829652ba554a69450ea1b43285d0aa1341e83505788f0de02d45a6b454728d516a2944a8850a5b0b59682b0558aa14828e514798f116c2d45a0a814e2985287b0f41e4340660ca1782e85c0b21602b8560800f81e03606a0d0198320620c01782e05a0881001f03c0740d81a0260480800f)]
theorem table35_0 : correct roots z35.1 d35_0 k35_0 = true := by decide +kernel
theorem single35_0 : fast roots z35.1 z35.2 d35_0 k35_0 1 = true := by decide +kernel
def q35_0 := quick z35.1 z35.2 d35_0 k35_0 2
theorem step35_0_0 : (pairRows.take 40).all q35_0 = true := by decide +kernel
theorem step35_0_1 : ((pairRows.drop 40).take 40).all q35_0 = true := by decide +kernel
theorem step35_0_2 : (((pairRows.drop 40).drop 40).take 40).all q35_0 = true := by decide +kernel
theorem step35_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q35_0 = true := by decide +kernel
theorem double35_0 : fast roots z35.1 z35.2 d35_0 k35_0 2 = true := by
  change pairRows.all q35_0 = true
  apply joinRows 40 step35_0_0
  apply joinRows 40 step35_0_1
  apply joinRows 40 step35_0_2
  exact step35_0_3
theorem checked35_0 : check roots z35.1 z35.2 d35_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table35_0 single35_0 double35_0
theorem pass35 : certify roots z35.1 z35.2 d35_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked35_0,Bool.and_self]
  · decide +kernel
theorem ready35 : ready (base roots) (OddTwo.Small.colour z35.1) z35.2 := word lab tri pass35
def batch : Palette := [z32, z33, z34, z35]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready32
  · exact ready33
  · exact ready34
  · exact ready35
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B32

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B36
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

def z36 : ℕ × Shade := ((recBits% 11 0x3846a154190320211c08602c01512a048082d03205242448838c2182300480860a6128230440640c4150290500900c81802c0540a00d), 1)
def d36_0 : Data := ⟨![[(7, 4), (8, 5), (5, 6), (2, 0), (6, 7)], [(5, 2), (7, 0), (0, 3), (8, 7), (2, 5)], [(3, 3), (1, 5), (4, 2), (7, 7), (8, 4)], [(4, 3), (3, 4), (5, 8), (1, 6), (6, 5)]], ![[[68], [68, 288]], [[5], [257], [288]], [[10], [18], [18, 192]], [[18], [18, 65]]]⟩
def k36_0 : Cache := ![(recBits% 11 0x3692d1da0a594ae95528a1d4368650aa1341e82bc3784f056a2d35a4b454728d518a2d44a8850c5acb51692d0558aa94828e518a28f31e23c05c0b51682a4540a60f81e83c8780d0198328640bc1742e05b0b21602b8550800f41e0350680cc190310600bc1702d0440800f81e0360680c8130240440800f),(recBits% 11 0x3692d0d2ca554a69450ea1942e85509a0af11e1bc05a8b4d692d051ca354628a512a214296c2d65a8b49572ac554aa149290518a28f41e43c45b8b616a2a4540a60f81ec3d0780ce198328640bc1742e05b0b41602b05507e0f81e83c06c0d0198320620c01702d04207c0f01a03204c09010),(recBits% 11 0x6d1da2b434ae95529a1b43285508a0f41a82bc4784f056a2d15a0a394628a512a1d432852d85acb49572ac554aa14929051ca31451e83c4780b816e2d85a8b415029c530a50f81ec3c8680ce1943205d0b41642c0550800fc1f03d06c0d01883005e0b8110210400740d81a03204c0900f),(recBits% 11 0xda4b476869652ba5143a8650ba1542684507a0d415e1bc2782b5169ad25a2a3945a8a512a1d432852d65a8b41572ac550a414628a3d0798f11702dc5a8b41522a05287c0f61e8340670ca1782e0580ae1582003e0780d81a0320620c01782d0440800f81d03806c0d0190260440800f)]
theorem table36_0 : correct roots z36.1 d36_0 k36_0 = true := by decide +kernel
theorem single36_0 : fast roots z36.1 z36.2 d36_0 k36_0 1 = true := by decide +kernel
def q36_0 := quick z36.1 z36.2 d36_0 k36_0 2
theorem step36_0_0 : (pairRows.take 40).all q36_0 = true := by decide +kernel
theorem step36_0_1 : ((pairRows.drop 40).take 40).all q36_0 = true := by decide +kernel
theorem step36_0_2 : (((pairRows.drop 40).drop 40).take 40).all q36_0 = true := by decide +kernel
theorem step36_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q36_0 = true := by decide +kernel
theorem double36_0 : fast roots z36.1 z36.2 d36_0 k36_0 2 = true := by
  change pairRows.all q36_0 = true
  apply joinRows 40 step36_0_0
  apply joinRows 40 step36_0_1
  apply joinRows 40 step36_0_2
  exact step36_0_3
theorem checked36_0 : check roots z36.1 z36.2 d36_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table36_0 single36_0 double36_0
theorem pass36 : certify roots z36.1 z36.2 d36_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked36_0,Bool.and_self]
  · decide +kernel
theorem ready36 : ready (base roots) (OddTwo.Small.colour z36.1) z36.2 := word lab tri pass36
def z37 : ℕ × Shade := ((recBits% 11 0x1a8520a40c2381101a02c04606a852124141482504205408624c41222424808911020c4146189010c210308600a4144280490880c81882a05006c0a80e), 6)
def d37_0 : Data := ⟨![[(2, 3), (5, 7), (3, 4), (1, 0), (8, 2)], [(7, 5), (8, 3), (3, 1), (5, 4), (6, 0)], [(7, 1), (4, 5), (5, 0), (2, 4), (6, 2)], [(6, 1), (7, 4), (8, 5), (4, 0), (0, 8)]], ![[], [], [[36], [68], [18, 36]], [[17], [192]]]⟩
def k37_0 : Cache := ![(recBits% 11 0x1b4768ad052ba534a28650ba1542283d05788f0de13c1780b5169ad25a2b414728c514a254428750c5b0b59682b055cab155292520a394628a3d0798f21e02e05b8b61522a0538a50f81ec3c8680ce1982e05b0b41642c0570ac1542003f07a0d8198320620b81682204007c0e01b03404c0800f),(recBits% 11 0x1b4968ad052ca574a28750da1542684507a0af0de13c15a8b4d692d151ca354628b512a214396b2d25a0ab9562aa520a394628a3d0790f11e02e05a8b415229c5307c0f61e0340670cc1943205e0ba1702d85a0b21602b0550800fc1e83c06c0d41983005c0b41102104007c0f01d03806c0d0190260440800f),(recBits% 11 0x6d25a3b436829652ba554a69450ea1b43285d09a1141e83505786f09e0ad45a6b494728d518a2d44a8850ea18b596a2d25a0ab15429051ca31451e83cc780b816a2a4540a50f81ec3d0780d01983205d0b81682c8580ae1001f03d0780d81a8340640c41802e05a0881001f03c06c0d0190260440800f),(recBits% 11 0x6d25a3b4368295d29a5143a86d0ba1141a82bc3784b51692d051ca354628a510a1d4296c2d65a8b49582ae554a414728c3c8788f01702dc5b0b51502985287c0f41e43c0680cc1943205e0b816c2d0570ac1001f83e07a0f01b0350660c81782e05a0841001f03c0700d81a0320480880f)]
theorem table37_0 : correct roots z37.1 d37_0 k37_0 = true := by decide +kernel
theorem single37_0 : fast roots z37.1 z37.2 d37_0 k37_0 1 = true := by decide +kernel
def q37_0 := quick z37.1 z37.2 d37_0 k37_0 2
theorem step37_0_0 : (pairRows.take 40).all q37_0 = true := by decide +kernel
theorem step37_0_1 : ((pairRows.drop 40).take 40).all q37_0 = true := by decide +kernel
theorem step37_0_2 : (((pairRows.drop 40).drop 40).take 40).all q37_0 = true := by decide +kernel
theorem step37_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q37_0 = true := by decide +kernel
theorem double37_0 : fast roots z37.1 z37.2 d37_0 k37_0 2 = true := by
  change pairRows.all q37_0 = true
  apply joinRows 40 step37_0_0
  apply joinRows 40 step37_0_1
  apply joinRows 40 step37_0_2
  exact step37_0_3
theorem checked37_0 : check roots z37.1 z37.2 d37_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table37_0 single37_0 double37_0
theorem pass37 : certify roots z37.1 z37.2 d37_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked37_0,Bool.and_self]
  · decide +kernel
theorem ready37 : ready (base roots) (OddTwo.Small.colour z37.1) z37.2 := word lab tri pass37
def z38 : ℕ × Shade := ((recBits% 11 0x6a048290108605407604a8950a4141282103204314624c412224044c6189110c1442804a092118228440640a0128240340600a00d), 2)
def d38_0 : Data := ⟨![[(7, 8), (2, 7), (1, 0), (8, 6), (5, 3)], [(5, 1), (4, 5), (2, 6), (7, 7), (3, 8)], [(8, 3), (7, 1), (6, 6), (4, 4), (3, 7)], [(1, 8), (5, 0), (8, 7), (6, 3), (0, 6)]], ![[[130]], [[48]], [[192], [9, 192]], [[65], [257], [65, 258]]]⟩
def k38_0 : Cache := ![(recBits% 11 0x6d15a1b414b295529a5143a85d0aa1341e833c4786f09e0ad45a6b4968a8d516a254428750c5b0b596a2d25a0ac1572ac524a414628a3cc790f116e2d85a0a814e2985287c0f61e43c0670cc1902f05b0b41642c0570aa1001f83e0780d81a8330640c01782e05a0881081e03a0700d8190260480800f),(recBits% 11 0x3692d1da2a574aa94d28a1d4368650ba1542283d06a0af11e13c1780b51692d051ca3145a8a512a1d4296b2d45a0ab9552a8524a414728c514798f21702dc5a8a915029c5307b0f41e0340670c81782e85a0b215c2a83f07a0f01a8340660c01782e05a0881081e03a0700d0130240440800f),(recBits% 11 0xda4b4768ad0d2ba554a68750ca1742684507a0cf11e02d45a4b414728d518a254428750a5acb49682b055caa954292520a31451e83c8788f01702dc5b0b51682a4538a614a1e83c8780d01983285e0b61682b8560aa0f81e83c06a0d01903005e0b81102104007c0f01d03806c0c8130240440800f),(recBits% 11 0x1b4968ed052ca574a69450ea1b42e84506788f09e0bc05a8b4d692d15a0a394628b510a1d432852d85a8b49682b0558aa94728a3d0798f21702dc5b0b415029c5287c0f61e83c0680cc1943205d0b816c2c0560aa1001f83e07a0f01b0350680cc1782e05a0881082003e0700d81a03204808810)]
theorem table38_0 : correct roots z38.1 d38_0 k38_0 = true := by decide +kernel
theorem single38_0 : fast roots z38.1 z38.2 d38_0 k38_0 1 = true := by decide +kernel
def q38_0 := quick z38.1 z38.2 d38_0 k38_0 2
theorem step38_0_0 : (pairRows.take 40).all q38_0 = true := by decide +kernel
theorem step38_0_1 : ((pairRows.drop 40).take 40).all q38_0 = true := by decide +kernel
theorem step38_0_2 : (((pairRows.drop 40).drop 40).take 40).all q38_0 = true := by decide +kernel
theorem step38_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q38_0 = true := by decide +kernel
theorem double38_0 : fast roots z38.1 z38.2 d38_0 k38_0 2 = true := by
  change pairRows.all q38_0 = true
  apply joinRows 40 step38_0_0
  apply joinRows 40 step38_0_1
  apply joinRows 40 step38_0_2
  exact step38_0_3
theorem checked38_0 : check roots z38.1 z38.2 d38_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table38_0 single38_0 double38_0
theorem pass38 : certify roots z38.1 z38.2 d38_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked38_0,Bool.and_self]
  · decide +kernel
theorem ready38 : ready (base roots) (OddTwo.Small.colour z38.1) z38.2 := word lab tri pass38
def z39 : ℕ × Shade := ((recBits% 11 0x708e10a8320a4042284302e03405808c0d51240412628c49882244188289310a18c29051094120230320620c0140260480500680c), 0)
def d39_0 : Data := ⟨![[(6, 3), (4, 7), (1, 4), (3, 2), (7, 5)], [(7, 6), (5, 3), (2, 2), (6, 5), (8, 1)], [(6, 1), (0, 8), (5, 6), (4, 3), (8, 4)], [(3, 3), (2, 5), (5, 1), (1, 6), (7, 7)]], ![[[18], [130]], [[288], [20, 288], [130, 288]], [[17], [65]], [[10], [12]]]⟩
def k39_0 : Cache := ![(recBits% 11 0x1b4768ad0da0a594aa94d28a1d43685d0aa1342283d05786f09e0ad35a4b4145a8a510a1d432852d85a8b49582ae554a494828e5187a0f31e43c05c0b716c2d45a0a914e2985287c0f41e0340670cc1902e85a0b21602a84007c0f01b0330640bc1702d0440840f81e03a0700d81a03204c09010),(recBits% 11 0x6d15a0a574aa94d0da1942e85508a0f41a82bc4784f0569ad25a2a3946a8b512a2143a862d85a8b49682b0554aa14928e5187a0f31e43c05c0b71682a4540a50f81ec3d0790f01a0338650bc1702d85a0b21602b8560aa1001f83d0780d41a0330640c41782e05a0881081f03c0700d0190260480880f),(recBits% 11 0xda3b4368295d29a514368650aa1141e82bc4786f096a2d25a2a3946a8c516a2944a8850ea14b616b2d45a4ab9562aa524a40f41e23c05c0b71682a4540a50f81e83c0680ca1902f05c0b61682b8550800fc1f03d0780d81a8340660c41802f05a0881082003e0780e81c03604c0880f),(recBits% 11 0x6d25a3b414b295529a1d43285d0aa1141e83505786f09e0bc05a6b456828c516a294428750ca14b616b2d45a4ac1572ac550a494728c5147a0f31e23c05c0b71682a4540a614a1f03d87a0f21a0330640bc1702d0590b015c2b05507e0f81b0330620c0178220400780e81c03204c08810)]
theorem table39_0 : correct roots z39.1 d39_0 k39_0 = true := by decide +kernel
theorem single39_0 : fast roots z39.1 z39.2 d39_0 k39_0 1 = true := by decide +kernel
def q39_0 := quick z39.1 z39.2 d39_0 k39_0 2
theorem step39_0_0 : (pairRows.take 40).all q39_0 = true := by decide +kernel
theorem step39_0_1 : ((pairRows.drop 40).take 40).all q39_0 = true := by decide +kernel
theorem step39_0_2 : (((pairRows.drop 40).drop 40).take 40).all q39_0 = true := by decide +kernel
theorem step39_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q39_0 = true := by decide +kernel
theorem double39_0 : fast roots z39.1 z39.2 d39_0 k39_0 2 = true := by
  change pairRows.all q39_0 = true
  apply joinRows 40 step39_0_0
  apply joinRows 40 step39_0_1
  apply joinRows 40 step39_0_2
  exact step39_0_3
theorem checked39_0 : check roots z39.1 z39.2 d39_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table39_0 single39_0 double39_0
theorem pass39 : certify roots z39.1 z39.2 d39_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked39_0,Bool.and_self]
  · decide +kernel
theorem ready39 : ready (base roots) (OddTwo.Small.colour z39.1) z39.2 := word lab tri pass39
def batch : Palette := [z36, z37, z38, z39]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready36
  · exact ready37
  · exact ready38
  · exact ready39
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B36

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B40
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

def z40 : ℕ × Shade := ((recBits% 11 0xe1090320211c0a81101a02b02602c01512a048490504a0840c6249011222041c61892122210310610c01442804a08a0c8128240360380680c), 3)
def d40_0 : Data := ⟨![[(6, 6), (1, 1), (2, 7), (8, 2), (5, 4)], [(5, 0), (3, 6), (0, 5), (6, 4), (7, 2)], [(5, 7), (3, 2), (7, 0), (8, 4), (4, 5)], [(8, 7), (4, 1), (7, 8), (2, 2), (1, 6)]], ![[[36], [36, 258]], [[129], [10, 129], [36, 129]], [[24], [24, 129]], [[6], [144], [6, 24]]]⟩
def k40_0 : Cache := ![(recBits% 11 0x1b45686d052ca554a69450ea1942a84d07a0cf11e1bc15a8b4d692d151ca354628a510a1d432852d85acb51582ae554a494828e518798f21e23c05b8b515029c5287c0f61e43c0680ce1943205d0b81682c8570ac1541f83d0780d81a8340640c41802f05c0b41102103c0740e01a03204c0900f),(recBits% 11 0x3692d1da2b434b295d2aa5143a86d0ba1542684505784f05e02d35a4b4146a8c516a29432852d85a8b41582aa550a494628a3d0798f21e22e05b8b61522a05307c0f61e83c0680ce198328640bc1702d85a0b01582a84007c0f01b0350680c41802d0440841001f03c0740e01a0260480800f),(recBits% 11 0xda4b456869652aa5143285d0aa1341e83505788f0de0ad35a2b414728d516a2944a8650a5b0b596a2d055cab1552a8524a414728c514798f21e22e05b8b616a2a4540a714c1ec3d0670cc1943205c0b61682c0570aa1001f03c06c0d4190310600bc168220420800f81e03a0700d01902604808810),(recBits% 11 0xda4b4768ad0d2ca574a686d0ca1742283d06788f0de0ad35a0a3545a8a512a21432852d85acb51682b0558aa954292520a31451e83cc780b616a2d0548a814e2943e07b0f41a0330640ba1702d0590ae1542003e07a0f01a8340660c81883005e0b81681f03c0740d81a03204808810)]
theorem table40_0 : correct roots z40.1 d40_0 k40_0 = true := by decide +kernel
theorem single40_0 : fast roots z40.1 z40.2 d40_0 k40_0 1 = true := by decide +kernel
def q40_0 := quick z40.1 z40.2 d40_0 k40_0 2
theorem step40_0_0 : (pairRows.take 40).all q40_0 = true := by decide +kernel
theorem step40_0_1 : ((pairRows.drop 40).take 40).all q40_0 = true := by decide +kernel
theorem step40_0_2 : (((pairRows.drop 40).drop 40).take 40).all q40_0 = true := by decide +kernel
theorem step40_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q40_0 = true := by decide +kernel
theorem double40_0 : fast roots z40.1 z40.2 d40_0 k40_0 2 = true := by
  change pairRows.all q40_0 = true
  apply joinRows 40 step40_0_0
  apply joinRows 40 step40_0_1
  apply joinRows 40 step40_0_2
  exact step40_0_3
theorem checked40_0 : check roots z40.1 z40.2 d40_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table40_0 single40_0 double40_0
theorem pass40 : certify roots z40.1 z40.2 d40_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked40_0,Bool.and_self]
  · decide +kernel
theorem ready40 : ready (base roots) (OddTwo.Small.colour z40.1) z40.2 := word lab tri pass40
def z41 : ℕ × Shade := ((recBits% 11 0x70954090520604c06808c0980aa254090d0298931048c89111220304498860c41282484608a1101882a0520a0130250300540a00f), 0)
def d41_0 : Data := ⟨![[(5, 1), (8, 7), (1, 5), (6, 2), (7, 3)], [(8, 8), (7, 1), (2, 5), (3, 3), (5, 7)], [(1, 4), (4, 3), (6, 5), (0, 1), (7, 7)], [(4, 5), (2, 6), (6, 4), (8, 3), (3, 1)]], ![[[258]], [[36]], [[17]], [[24], [5, 24], [24, 288]]]⟩
def k41_0 : Cache := ![(recBits% 11 0x1b4968ed152ca574aa9450ea1542684505784f05e02d35a4b456828d516a2943a8650a5b0b51692d0560ab15429251ca31451e83c8788b816e2d85a8a915029c5307c0f61e83c8780d019c330650c81782e85b0b41642c0570aa1001f03d0780d81a8320620c01782e05a0881081f03806c0d0190260480800f),(recBits% 11 0x6d1da2b434b295529a1d4368650ba13422833c4786f09e02d45a6b494728d518a2944a8850ea14b616a2d255caa954292520a394628a3cc790f11e02dc5a8a814e2985287c0f41e43c0680ce1943205e0ba1702d85a0b015c2b0550800f41e0340660c81882f05c0b41102103c0740d01902604808810),(recBits% 11 0x1b4968ed15a1b414b295d2aa534a28750da1942e84d06a0af0de0bc05a6b496828d518a2d43a8650a5b0b59692d055caa954292518a28f41e63c8780b816e2d85a8b415229c5307c0f61e8340670cc1902f05d0b815c2a84007e0f81e83c06a0d01983105e0b81682204007c0e81b03204c08810),(recBits% 11 0xda4b4568295529a5143a8650ba1542683d06788f0de02d45a6b4968a8e51aa3145a8a512a2143a8650a5acb49682b055caa149290518a28f41e63c8788b816e2d85a0a91502985287b0f21a0338660bc1742e0590b015c2b03f07c0f01a8340660c81802f05a0841001e03a06c0c8130240440800f)]
theorem table41_0 : correct roots z41.1 d41_0 k41_0 = true := by decide +kernel
theorem single41_0 : fast roots z41.1 z41.2 d41_0 k41_0 1 = true := by decide +kernel
def q41_0 := quick z41.1 z41.2 d41_0 k41_0 2
theorem step41_0_0 : (pairRows.take 40).all q41_0 = true := by decide +kernel
theorem step41_0_1 : ((pairRows.drop 40).take 40).all q41_0 = true := by decide +kernel
theorem step41_0_2 : (((pairRows.drop 40).drop 40).take 40).all q41_0 = true := by decide +kernel
theorem step41_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q41_0 = true := by decide +kernel
theorem double41_0 : fast roots z41.1 z41.2 d41_0 k41_0 2 = true := by
  change pairRows.all q41_0 = true
  apply joinRows 40 step41_0_0
  apply joinRows 40 step41_0_1
  apply joinRows 40 step41_0_2
  exact step41_0_3
theorem checked41_0 : check roots z41.1 z41.2 d41_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table41_0 single41_0 double41_0
theorem pass41 : certify roots z41.1 z41.2 d41_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked41_0,Bool.and_self]
  · decide +kernel
theorem ready41 : ready (base roots) (OddTwo.Small.colour z41.1) z41.2 := word lab tri pass41
def z42 : ℕ × Shade := ((recBits% 11 0x384b08d419052021142184102202c0454490d0520840c8150218931048890912220418610c1124244480600a41282484808c1101883004e06c0a00d), 5)
def d42_0 : Data := ⟨![[(5, 2), (6, 1), (2, 0), (1, 4), (7, 3)], [(8, 8), (6, 7), (1, 6), (5, 1), (7, 2)], [(3, 2), (5, 8), (7, 1), (4, 0), (8, 4)], [(2, 2), (4, 3), (8, 0), (6, 8), (0, 6)]], ![[[192], [3, 192]], [[258], [129, 258], [192, 258]], [[24], [144], [144, 264]], [[257], [6, 257]]]⟩
def k42_0 : Cache := ![(recBits% 11 0xda4b4768ad0d2ca574aa94d28a1d43285508a0f41a82bc3780b4d692d15a0a3145a8a510a1d432852d85acb51682b055caa14928e5147a0f31e43c45c0b716a2a4540a60f81ec3d0780d01943205e0b816c2d0590b015c2b05507e0f41e0360660c81883005e0b81682203e0780e81c03204c08810),(recBits% 11 0xda4b456869652ba5543a85d09a1141e833c3784f0169ad25a2a3545a8a510a1d4296c2d65a0ac1572ac550a494828e5147a0f11e02e05b0b415229c530a50f81e83c8780d019c330650c81782e85a0b21602b8560aa1001f83e07a0f01b0350660c81883005e0b81102103e0740d81a0320480800f),(recBits% 11 0x1b4768ad052ba554a686d0ba1542283d06a0af11e0bc05a8b414728d516a2944a8850ca14b616b2d45a4ac1572ac554aa14828e518a28f41e43c05c0b716c2d0548a714a1f03c8660ca1902f05c0b61682c8570ac1542003f07c0f41b0340660c41802f0440841001e03a0700d01902604808810),(recBits% 11 0xda4b47686d052ca574a69450ea1b42e85508a0af11e0bc05a8b496828e51aa3145a8a510a1d432852d45a4b41582ac554a394628a3cc790f01702dc5b0b51502985287c0f61e83c0680ce1982f05d0b81682c0570aa1001f83e06c0d41983205e0b81682204007c0e01b03404808810)]
theorem table42_0 : correct roots z42.1 d42_0 k42_0 = true := by decide +kernel
theorem single42_0 : fast roots z42.1 z42.2 d42_0 k42_0 1 = true := by decide +kernel
def q42_0 := quick z42.1 z42.2 d42_0 k42_0 2
theorem step42_0_0 : (pairRows.take 40).all q42_0 = true := by decide +kernel
theorem step42_0_1 : ((pairRows.drop 40).take 40).all q42_0 = true := by decide +kernel
theorem step42_0_2 : (((pairRows.drop 40).drop 40).take 40).all q42_0 = true := by decide +kernel
theorem step42_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q42_0 = true := by decide +kernel
theorem double42_0 : fast roots z42.1 z42.2 d42_0 k42_0 2 = true := by
  change pairRows.all q42_0 = true
  apply joinRows 40 step42_0_0
  apply joinRows 40 step42_0_1
  apply joinRows 40 step42_0_2
  exact step42_0_3
theorem checked42_0 : check roots z42.1 z42.2 d42_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table42_0 single42_0 double42_0
theorem pass42 : certify roots z42.1 z42.2 d42_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked42_0,Bool.and_self]
  · decide +kernel
theorem ready42 : ready (base roots) (OddTwo.Small.colour z42.1) z42.2 := word lab tri pass42
def z43 : ℕ × Shade := ((recBits% 11 0x1c2150aa0d409030861040b602a8950a0a410818c4988246448831041843004909112021030051094124238320600a8130250480580a80d), 2)
def d43_0 : Data := ⟨![[(2, 3), (6, 6), (8, 5), (5, 8), (3, 0)], [(4, 4), (5, 0), (6, 1), (8, 6), (7, 3)], [(6, 0), (7, 8), (1, 7), (5, 4), (0, 3)], [(2, 8), (8, 4), (7, 7), (4, 3), (1, 1)]], ![[[12], [72], [264]], [[144]], [[129], [6, 129]], [[258], [144, 258]]]⟩
def k43_0 : Cache := ![(recBits% 11 0x3692d0da0a574a68750ba1542283505788f0de13c05a6b4968ad051ca3545a8a512a2143a8650a5a8b41582ae558a494828a3d0788f01702d85a8a914e2985287b0f41e43c0680ce1983285e0ba1702d0590ae1582a83f07a0d41a0330640c01782e05a0841001f03a0700d8130240440800f),(recBits% 11 0x3692d15a0a554a69450ea1942e85509a0f415e1bc1780b4d6928d518a2d4528850ea18b616b2d25a0ac1572aa524a414628a3d0798f21702dc5b0b41522a05287c0f61e4340670cc1942f05c0b61642c0570ac1001f83e07a0f01b0350680cc1883005e0b8168220420800f01d0360680c8130240440800f),(recBits% 11 0x6d25a2b4368295d2aa534a28750da1542283d06788f0de12d45a6b494728d514a1d4296c2d65a8ac1562aa520a39461e83c8788f01702d45a0a714c2943e07b0f41e43c0680ce198328640bc1742d85a0b015c2a84007e0f81e83c06c0cc1903005c0b41102103e0700d81a0320480800f),(recBits% 11 0x3692d1da2b414b295528a1b43284d08a0f415e23c3782f016a2d15a0a3545a8a512a214296c2d65a8b49582ae558a494828e518a28f41e43c4780b816e2d4540a714c2943d0790f01a0330650b816c2d0590ae1582003f07c0f41a8340640c41802e05a0841001f03a0700d81a0240440800f)]
theorem table43_0 : correct roots z43.1 d43_0 k43_0 = true := by decide +kernel
theorem single43_0 : fast roots z43.1 z43.2 d43_0 k43_0 1 = true := by decide +kernel
def q43_0 := quick z43.1 z43.2 d43_0 k43_0 2
theorem step43_0_0 : (pairRows.take 40).all q43_0 = true := by decide +kernel
theorem step43_0_1 : ((pairRows.drop 40).take 40).all q43_0 = true := by decide +kernel
theorem step43_0_2 : (((pairRows.drop 40).drop 40).take 40).all q43_0 = true := by decide +kernel
theorem step43_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q43_0 = true := by decide +kernel
theorem double43_0 : fast roots z43.1 z43.2 d43_0 k43_0 2 = true := by
  change pairRows.all q43_0 = true
  apply joinRows 40 step43_0_0
  apply joinRows 40 step43_0_1
  apply joinRows 40 step43_0_2
  exact step43_0_3
theorem checked43_0 : check roots z43.1 z43.2 d43_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table43_0 single43_0 double43_0
theorem pass43 : certify roots z43.1 z43.2 d43_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked43_0,Bool.and_self]
  · decide +kernel
theorem ready43 : ready (base roots) (OddTwo.Small.colour z43.1) z43.2 := word lab tri pass43
def batch : Palette := [z40, z41, z42, z43]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready40
  · exact ready41
  · exact ready42
  · exact ready43
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B40

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B44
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

def z44 : ℕ × Shade := ((recBits% 11 0x1c25846a1c2184102a0440680b01180aa254082904a0840a810c4988224410610c1180244430610a0128230440640c41802804c0940b80d), 0)
def d44_0 : Data := ⟨![[(2, 5), (7, 1), (8, 4), (3, 8), (5, 6)], [(4, 6), (7, 8), (6, 7), (2, 3), (8, 2)], [(5, 1), (1, 8), (6, 6), (4, 3), (7, 4)], [(3, 4), (8, 1), (1, 6), (5, 8), (6, 5)]], ![[], [[192], [20, 192]], [[18], [18, 65]], [[10], [258], [33, 258]]]⟩
def k44_0 : Cache := ![(recBits% 11 0x6d1da1b414b294d28a1d43685d09a1141a82bc4786f09e02d45a6b496828e51aa3145289510a1d4296c2d45a4b41582ae554a494828e514798f21e23c05b8b616a2a0530a50f81e83c8780d019c3305e0ba16c2d0590b015c2b04007c0f41b0340640bc1702d0440841001f03a06c0d0130240440800f),(recBits% 11 0x1b4768ad0da0a554a69450da1942e85508a0d415e1bc05a8b4d6928e51aa2944a8750a5b0b59692d0560aa954292520a31451e83cc788b616a2d0548a814e2985287b0f41e4340660ca1782e85c0b61642c0570ac1001e83c06c0d41a0330640c41802f05c0881001f03c0740d8190240440800f),(recBits% 11 0x6d25a3b456869652aa534a28750da1942a84d08a0f41a82bc3782f01692d15a0a354628a50ea194296c2d65a4b41572aa550a494828c3d0790f11702dc5b0b515029c5307c0f41e43c0680cc1942e05a0b215c2b0550800fc1f03d0780d81a8340620c01702d0440841001e03a0700d8190260480880f),(recBits% 11 0x6d25a2b414b295d2aa1b42a84d08a0f415e1bc2782f016a2d35a4b456828e51aa2d45289510a1d432852d65a8b49572ac554a414728a3d0790f11e02e05b0b51682a4538a60f81ec3d0790d019c330640bc1742d8580ae1582a84007e0f81e83606a0c41802e0440840f81e03a06c0d0190260480800f)]
theorem table44_0 : correct roots z44.1 d44_0 k44_0 = true := by decide +kernel
theorem single44_0 : fast roots z44.1 z44.2 d44_0 k44_0 1 = true := by decide +kernel
def q44_0 := quick z44.1 z44.2 d44_0 k44_0 2
theorem step44_0_0 : (pairRows.take 40).all q44_0 = true := by decide +kernel
theorem step44_0_1 : ((pairRows.drop 40).take 40).all q44_0 = true := by decide +kernel
theorem step44_0_2 : (((pairRows.drop 40).drop 40).take 40).all q44_0 = true := by decide +kernel
theorem step44_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q44_0 = true := by decide +kernel
theorem double44_0 : fast roots z44.1 z44.2 d44_0 k44_0 2 = true := by
  change pairRows.all q44_0 = true
  apply joinRows 40 step44_0_0
  apply joinRows 40 step44_0_1
  apply joinRows 40 step44_0_2
  exact step44_0_3
theorem checked44_0 : check roots z44.1 z44.2 d44_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table44_0 single44_0 double44_0
theorem pass44 : certify roots z44.1 z44.2 d44_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked44_0,Bool.and_self]
  · decide +kernel
theorem ready44 : ready (base roots) (OddTwo.Small.colour z44.1) z44.2 := word lab tri pass44
def z45 : ℕ × Shade := ((recBits% 11 0x1a8550641c2181501602301542a8121240416818c4122222440831052083084909010a188308600a0124238330540a01201a0320600b015), 2)
def d45_0 : Data := ⟨![[(8, 7), (5, 0), (7, 1), (6, 5), (3, 6)], [(5, 7), (6, 0), (2, 4), (1, 3), (7, 6)], [(1, 6), (4, 3), (6, 8), (3, 0), (8, 5)], [(8, 1), (4, 0), (7, 7), (0, 5), (5, 6)]], ![[], [[6], [68]], [[10], [10, 17], [10, 68]], [[144], [144, 288]]]⟩
def k45_0 : Cache := ![(recBits% 11 0x1b4968ed152ba554a68750da1942e84d08a0f419e23c1780b5168ad051ca3545a8a512a21432852d45a4b41582ac554aa14928e5187a0f31e43c05c0b61682a4540a714a1ec3d0790d019c328640bc1742e05b0b41642c0570ac1541f83e07a0f01a0330640c01702d0440841001f03806c0d0190260480880f),(recBits% 11 0xda4b4768ad0d2ca574aa94d28a1d42e85509a0f41a82bc3784f0169ad25a2b414628b514a21432852d85acb41582a8524a41471e83cc788b816e2d4548a814e2983e07b0f41e4340670ca1902f05c0b61682c8580ae1582a84007e0f41e0360680cc190310600bc1702d04407c0e01a03204c0880f),(recBits% 11 0x368ed0da0a554a69450da1942e84507a0af11e1bc1780b4d692d051ca3545a89510a1d432852d85a4b41582ae550a494828c5147a0f31e43c05b8b616a2d0548a814e2985287c0f41e0340670cc1902f05d0b81642c0550800f41e0340660c41782e05a0881082003e0740e01b03404c08810),(recBits% 11 0x1b4768ad0d2ca574aa94d0ea1b43285d09a0f419e23c3782f016a2d051ca3545a8a512a194296c2d65a8b49682b055cab1552a8524a31451e63c8780b616a2d0538a614a1f03d8780d019c3305e0ba1702d0590ae1542003f07c0f41e0360680cc1903105e0b81102103e0780d81a03204c0880f)]
theorem table45_0 : correct roots z45.1 d45_0 k45_0 = true := by decide +kernel
theorem single45_0 : fast roots z45.1 z45.2 d45_0 k45_0 1 = true := by decide +kernel
def q45_0 := quick z45.1 z45.2 d45_0 k45_0 2
theorem step45_0_0 : (pairRows.take 40).all q45_0 = true := by decide +kernel
theorem step45_0_1 : ((pairRows.drop 40).take 40).all q45_0 = true := by decide +kernel
theorem step45_0_2 : (((pairRows.drop 40).drop 40).take 40).all q45_0 = true := by decide +kernel
theorem step45_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q45_0 = true := by decide +kernel
theorem double45_0 : fast roots z45.1 z45.2 d45_0 k45_0 2 = true := by
  change pairRows.all q45_0 = true
  apply joinRows 40 step45_0_0
  apply joinRows 40 step45_0_1
  apply joinRows 40 step45_0_2
  exact step45_0_3
theorem checked45_0 : check roots z45.1 z45.2 d45_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table45_0 single45_0 double45_0
theorem pass45 : certify roots z45.1 z45.2 d45_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked45_0,Bool.and_self]
  · decide +kernel
theorem ready45 : ready (base roots) (OddTwo.Small.colour z45.1) z45.2 := word lab tri pass45
def z46 : ℕ × Shade := ((recBits% 11 0x709611c215024142284302603b0154690904a0840c814c5188242480898c2182240428620c014422844054098128240340640b00c), 2)
def d46_0 : Data := ⟨![[(8, 5), (5, 3), (4, 7), (7, 0), (3, 1)], [(2, 5), (6, 6), (8, 0), (1, 7), (7, 1)], [(4, 8), (8, 3), (7, 5), (6, 7), (5, 0)], [(2, 3), (1, 8), (6, 4), (5, 7), (0, 5)]], ![[[24], [24, 130]], [[6]], [], [[5], [68], [9, 68]]]⟩
def k46_0 : Cache := ![(recBits% 11 0x6d25a3b454ae95529a1d4368650ba1342283d06788f09e0bc05a8b456828e518a2944a8750ca14b596a2d0560ab9562aa550a494728c5147a0f31e02dc5b0b41522a0538a50f61e4340670ca1902f05b0b41642c05507c0f41e0350680cc1903005c0b41102104007c0f01d03806c0d0190240440800f),(recBits% 11 0xda4b47686d052ca574a28750ba1542684506a0af0de13c05a6b4968ad0518a2d4528850ea14b616b2d45a0ac1572ac524a41451e83cc790f016e2d85a8a915029c530a50f81ec3d0790d019c330650bc16c2d0590b015c2b0550800fc1e8360680cc1903105e0b8168220400740e01b0340440800f),(recBits% 11 0x1b4768ad052ca574aa9450ea1b43285509a1141de23c1780b5169ad151ca3545289510a194296c2d45a0ac1562aa51ca31451e63c8788b716c2d45a0a814e2985287c0f61e4340670cc1942e85c0b61642c05707e0f81e83c06c0d41a0330640c41782e05a0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0xda4b436829652ba554a69450ea1b43285508a0f415e23c3782f016a2d35a2b414728d518a2143a8650a5b0b59692b055ca414628a3d0790f11e02e05b0b514e2985287b0f41e43c0680ce1983285e0ba1702d0580ae1582003f07c0f41b0350640bc1702d0440841001c0340480880f)]
theorem table46_0 : correct roots z46.1 d46_0 k46_0 = true := by decide +kernel
theorem single46_0 : fast roots z46.1 z46.2 d46_0 k46_0 1 = true := by decide +kernel
def q46_0 := quick z46.1 z46.2 d46_0 k46_0 2
theorem step46_0_0 : (pairRows.take 40).all q46_0 = true := by decide +kernel
theorem step46_0_1 : ((pairRows.drop 40).take 40).all q46_0 = true := by decide +kernel
theorem step46_0_2 : (((pairRows.drop 40).drop 40).take 40).all q46_0 = true := by decide +kernel
theorem step46_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q46_0 = true := by decide +kernel
theorem double46_0 : fast roots z46.1 z46.2 d46_0 k46_0 2 = true := by
  change pairRows.all q46_0 = true
  apply joinRows 40 step46_0_0
  apply joinRows 40 step46_0_1
  apply joinRows 40 step46_0_2
  exact step46_0_3
theorem checked46_0 : check roots z46.1 z46.2 d46_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table46_0 single46_0 double46_0
theorem pass46 : certify roots z46.1 z46.2 d46_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked46_0,Bool.and_self]
  · decide +kernel
theorem ready46 : ready (base roots) (OddTwo.Small.colour z46.1) z46.2 := word lab tri pass46
def z47 : ℕ × Shade := ((recBits% 11 0xe12c2320a10c0981101d80aa2542a8121240414815021882464488891020c41060892120218428600a2140250490901181902a05006c0a00d), 2)
def d47_0 : Data := ⟨![[(5, 8), (6, 3), (8, 7), (7, 0), (4, 6)], [(5, 0), (1, 6), (3, 3), (8, 5), (7, 8)], [(6, 4), (0, 7), (1, 0), (3, 6), (8, 1)], [(5, 3), (7, 1), (6, 6), (4, 8), (2, 0)]], ![[], [[10], [258]], [[9], [9, 288]], [[20]]]⟩
def k47_0 : Cache := ![(recBits% 11 0x1b4968ed0d2ca574a69450ea1b42a84d08a0cf11e13c05a4b456828e518a2d4528950ea14b616b2d4560ab954292520a39451e63c8788b816e2d85a8a814e2983d87a0f21e0338660c81742d85a0b015c2b0550800fc1f03d0780d81a8340660c81882f05c0b41102104007c0e81c0360680c8130240440800f),(recBits% 11 0x1b4968ad0d2ca534a28750aa0f41a82bc3784f05e02d25a2b4146a8c514a21432852d65a4b41582ae558aa95429251ca31451e83cc790f11702d85a8a915029c3e07b0f21e0340670ca1902f05d0b81682c8580ae1582a84007e0f41e0360640c41802e0420800f01d03806c0d0190260480880f),(recBits% 11 0x6d1da2b434aa94d28a1b42e85508a0f415e23c3784f056a2d35a4b456828e51aa2d44a8850ea14b616a2d2560ab956292520a38f41e63c8788f01702dc5b0b51682a4538a50f41e43c0680ce198328640bc1742d0590b015c2003e07a0d8198320620b41102103e0780e01b03204c0900f),(recBits% 11 0x6d25a3b456869652ba554a69450ea1b43285d09a0f41a82bc4786f016a2d25a0a3946a8c514a25442872d85a4b41572aa550a494828c5147a0f21e22dc5b0b51522a05307c0f41e0330650bc1702d85a0b215c2b05507e0f81e83c06c0d41a0330640c01782e05a0800f81e03806c0c8130240440800f)]
theorem table47_0 : correct roots z47.1 d47_0 k47_0 = true := by decide +kernel
theorem single47_0 : fast roots z47.1 z47.2 d47_0 k47_0 1 = true := by decide +kernel
def q47_0 := quick z47.1 z47.2 d47_0 k47_0 2
theorem step47_0_0 : (pairRows.take 40).all q47_0 = true := by decide +kernel
theorem step47_0_1 : ((pairRows.drop 40).take 40).all q47_0 = true := by decide +kernel
theorem step47_0_2 : (((pairRows.drop 40).drop 40).take 40).all q47_0 = true := by decide +kernel
theorem step47_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q47_0 = true := by decide +kernel
theorem double47_0 : fast roots z47.1 z47.2 d47_0 k47_0 2 = true := by
  change pairRows.all q47_0 = true
  apply joinRows 40 step47_0_0
  apply joinRows 40 step47_0_1
  apply joinRows 40 step47_0_2
  exact step47_0_3
theorem checked47_0 : check roots z47.1 z47.2 d47_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table47_0 single47_0 double47_0
theorem pass47 : certify roots z47.1 z47.2 d47_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked47_0,Bool.and_self]
  · decide +kernel
theorem ready47 : ready (base roots) (OddTwo.Small.colour z47.1) z47.2 := word lab tri pass47
def batch : Palette := [z44, z45, z46, z47]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready44
  · exact ready45
  · exact ready46
  · exact ready47
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B44
