module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0x1a8720a4042081301981300542a812120a4128210218a24244082904180248488850c41843005108c114190300540a40d81602a0500700c), 1)
def d16_0 : Data := ⟨![[(7, 6), (6, 0), (1, 3), (5, 8), (8, 7)], [(3, 4), (8, 3), (0, 8), (7, 2), (5, 7)], [(4, 3), (2, 4), (5, 0), (6, 6), (7, 8)], [(6, 7), (4, 5), (2, 3), (3, 8), (8, 6)]], ![[[130]], [[33], [257], [130, 257]], [[36], [144], [36, 144]], [[12], [24], [24, 36]]]⟩
def k16_0 : Cache := ![(recBits% 11 0x1b45686d052ba554a69450da1742a84507a0d415e23c3784b5169ad25a2a3545a89510a1d4316c2d65a8b41582ae558aa1492905147a0f21e23c05c0b616a2a4538a614a1ec3d0790f01a0338660ca1902f05d0b41642c0570ac1001f83e07a0f01b0350660c41802f05a0880f81e03806c0d0190260480800f),(recBits% 11 0x368ed15a0a594ae9550ea1942a84d08788f09e0bc05a8b4968a8c516a2944a8650a5b0b51692b055cab1552a8524a41451e63c8788f016e2d85a8b414c2943d87a0f21a0330650c81782e85c0b61682c8580ac1542003f07c0f41b0350680cc1883005c0881081f03c0700d0190260480800f),(recBits% 11 0x3692d1da1b414b295d2aa534a28750da1942e85509a1141e82bc2782f0169ad251aa3145a8a510a1d432852d85a8b49682b0558aa14928e5187a0f31e22e05a0a91502985287c0f61e83c8680ce1982f05d0b61642b8560800fc1f03c06c0d0198320620c01702d0420800f01d03806c0c8130240440800f),(recBits% 11 0x6d1da2b414aa94d28a1b43285d0aa1141e83505788f0de12d45a6b496828e51aa3145a89510a1d432852d85a8b49582ae554a494828c3d0798f21e02dc5a8b41522a0538a614a1f03d0680ce1902f05d0b81682c0570aa1001e0340660c81882f05c0b41101f03c0740e01a0260480880f)]
theorem table16_0 : correct roots z16.1 d16_0 k16_0 = true := by decide +kernel
theorem single16_0 : fast roots z16.1 z16.2 d16_0 k16_0 1 = true := by decide +kernel
def q16_0 := quick z16.1 z16.2 d16_0 k16_0 2
theorem step16_0_0 : (pairRows.take 40).all q16_0 = true := by decide +kernel
theorem step16_0_1 : ((pairRows.drop 40).take 40).all q16_0 = true := by decide +kernel
theorem step16_0_2 : (((pairRows.drop 40).drop 40).take 40).all q16_0 = true := by decide +kernel
theorem step16_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q16_0 = true := by decide +kernel
theorem double16_0 : fast roots z16.1 z16.2 d16_0 k16_0 2 = true := by
  change pairRows.all q16_0 = true
  apply joinRows 40 step16_0_0
  apply joinRows 40 step16_0_1
  apply joinRows 40 step16_0_2
  exact step16_0_3
theorem checked16_0 : check roots z16.1 z16.2 d16_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table16_0 single16_0 double16_0
theorem pass16 : certify roots z16.1 z16.2 d16_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked16_0,Bool.and_self]
  · decide +kernel
theorem ready16 : ready (base roots) (OddTwo.Small.colour z16.1) z16.2 := word lab tri pass16
def z17 : ℕ × Shade := ((recBits% 11 0x1c2584240c2381501a02c04600a8950aa048282904a07316488889052083004889010c18830052092120230450640c4140250340640c014), 1)
def d17_0 : Data := ⟨![[(2, 0), (8, 6), (7, 4), (6, 5), (4, 8)], [(1, 5), (7, 3), (5, 0), (2, 8), (6, 7)], [(5, 5), (6, 6), (1, 2), (8, 3), (3, 0)], [(3, 3), (4, 7), (7, 0), (5, 6), (0, 5)]], ![[[20]], [[6], [36]], [[288], [12, 288], [72, 288]], [[17], [24], [24, 130]]]⟩
def k17_0 : Cache := ![(recBits% 11 0xda4b4768ad052ba554a28750da1542684507a0af11e0bc05a6b456828e51aa294428650a5b0b49682b0558aa94928e518a28f31e43c4780b816e2d85a8a91502985287a0f21e0338650ba1702d85a0b015c2a84007e0f81b0350680cc190310600bc1702d0440841001f03a0700d81a02604808810),(recBits% 11 0x3692d1da1b414b295529a5143a86d0ca1742283d06a0af0de13c05a8b4d692d051ca354628950ea14b596a2d25a0ab1552a8520a39451e83cc788f01702d0548a814c2943e07b0f41e4340660ca1902f05d0b81642c0570ac1542003e07a0f01b0350680cc1883005e0b81682003e0740d81a03204c09010),(recBits% 11 0x1b4968695529a5143a85d0aa1341e83505788f0de13c05a8b4d68ad051ca3545289510a1d432852d65a8b41582ae550a494728a3d0798f21e22e05b0b51522a0538a60f61e83c8680ce198328640bc16c2d0590b015c2a83f07c0f01a8330640c01702d0440840f81e03a0700d81a0320480800f),(recBits% 11 0x6d25a2b436829652ba554a68750da1942e85508a0f415e23c3782f016a2d35a0a3945a8a510a194296c2d65a8b49582ae558aa95429051ca30f41e43c05c0b616a29c530a50f61e8340670cc1902f05d0b815c2a84007c0f41b0350680cc1802f05c0881082003c0700d81a0320480800f)]
theorem table17_0 : correct roots z17.1 d17_0 k17_0 = true := by decide +kernel
theorem single17_0 : fast roots z17.1 z17.2 d17_0 k17_0 1 = true := by decide +kernel
def q17_0 := quick z17.1 z17.2 d17_0 k17_0 2
theorem step17_0_0 : (pairRows.take 40).all q17_0 = true := by decide +kernel
theorem step17_0_1 : ((pairRows.drop 40).take 40).all q17_0 = true := by decide +kernel
theorem step17_0_2 : (((pairRows.drop 40).drop 40).take 40).all q17_0 = true := by decide +kernel
theorem step17_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q17_0 = true := by decide +kernel
theorem double17_0 : fast roots z17.1 z17.2 d17_0 k17_0 2 = true := by
  change pairRows.all q17_0 = true
  apply joinRows 40 step17_0_0
  apply joinRows 40 step17_0_1
  apply joinRows 40 step17_0_2
  exact step17_0_3
theorem checked17_0 : check roots z17.1 z17.2 d17_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17_0 single17_0 double17_0
theorem pass17 : certify roots z17.1 z17.2 d17_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked17_0,Bool.and_self]
  · decide +kernel
theorem ready17 : ready (base roots) (OddTwo.Small.colour z17.1) z17.2 := word lab tri pass17
def z18 : ℕ × Shade := ((recBits% 11 0x1c2550aa0c8081302203aa2542a812020b40a810c518824248088106186214308520a2140250460880cc150290480640b015), 0)
def d18_0 : Data := ⟨![[(5, 4), (7, 6), (0, 7), (2, 3), (3, 5)], [(4, 3), (6, 2), (7, 5), (3, 4), (8, 7)], [(7, 2), (5, 3), (8, 5), (1, 1), (6, 7)], [(5, 6), (1, 7), (2, 5), (6, 8), (8, 2)]], ![[[5], [129]], [[24], [72]], [[258], [288]], [[6], [6, 48]]]⟩
def k18_0 : Cache := ![(recBits% 11 0x3692d1da2b434ae95529a5143a8650ba1542684506a0af11e1bc2780b5169ad25a0a3946a8c514a254296a2d25a0ac1562aa550a494828c3d0798f21e22e05b0b51522a05307b0f41e43c0680ca1902f05d0b816c2c0560aa0f81e83c06a0d01903005c0b41102003e0780e8190260480800f),(recBits% 11 0x6d1da2b4368295529a514368650ba1141e83505788f0de02d45a6b454728d516a2944a8850c5b0b51582ae558aa14928e5147a0f31e43c45c0b716c2d45a0a915029c5287c0f419c330650bc1702d8590b01582003e07a0f01b0340660c81882f05c0b4110210400780e81c0360680c8130240440800f),(recBits% 11 0x6d25a0a594ae94d28a1d42a84d08a0d415e1bc2782b51692d151ca3145a89510a1cb596a2d0558aa95429051ca31451e83cc790f01702dc5b0b41522a05387c0f61e83c8670cc1943205e0b816c2d0590b01582a84007e0f81e83c06c0d0198320620bc1702d0440800f81d03806c0d0190260440800f),(recBits% 11 0xda3b4568695d2aa534a286d0ca1541e83505788f09e0bc05a8b4d692d15a0a394628a512a2143a8650a5b0b51692d0560aa95429251ca31451e83c8788b816e2d4540a714c1ec3d0790f01a0338640bc1742e05a0b21602b0550800f41e03606a0d01883005e0b81682103c0740e01a0260480880f)]
theorem table18_0 : correct roots z18.1 d18_0 k18_0 = true := by decide +kernel
theorem single18_0 : fast roots z18.1 z18.2 d18_0 k18_0 1 = true := by decide +kernel
def q18_0 := quick z18.1 z18.2 d18_0 k18_0 2
theorem step18_0_0 : (pairRows.take 40).all q18_0 = true := by decide +kernel
theorem step18_0_1 : ((pairRows.drop 40).take 40).all q18_0 = true := by decide +kernel
theorem step18_0_2 : (((pairRows.drop 40).drop 40).take 40).all q18_0 = true := by decide +kernel
theorem step18_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q18_0 = true := by decide +kernel
theorem double18_0 : fast roots z18.1 z18.2 d18_0 k18_0 2 = true := by
  change pairRows.all q18_0 = true
  apply joinRows 40 step18_0_0
  apply joinRows 40 step18_0_1
  apply joinRows 40 step18_0_2
  exact step18_0_3
theorem checked18_0 : check roots z18.1 z18.2 d18_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table18_0 single18_0 double18_0
theorem pass18 : certify roots z18.1 z18.2 d18_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked18_0,Bool.and_self]
  · decide +kernel
theorem ready18 : ready (base roots) (OddTwo.Small.colour z18.1) z18.2 := word lab tri pass18
def z19 : ℕ × Shade := ((recBits% 11 0xe13a855064142081502604405808c0150a414808290420640a62c90920224418820c2180240310610c0128220320600980d01902c0540a00d), 1)
def d19_0 : Data := ⟨![[(6, 2), (7, 7), (5, 3), (8, 5), (0, 8)], [(4, 8), (3, 6), (8, 2), (6, 0), (7, 4)], [(8, 0), (5, 6), (4, 2), (2, 3), (6, 7)], [(5, 7), (7, 0), (3, 8), (1, 3), (2, 2)]], ![[[65], [257], [65, 144]], [], [[20]], [[10], [5, 10]]]⟩
def k19_0 : Cache := ![(recBits% 11 0xda4b436829652aa534a28750ca1541a82bc4786f096a2d35a0a394628a510a1d4296c2d65a4ac1572ac554a39461e83c4780b816e2d45a0a814c2943e07b0f41e0340670cc1943205e0ba1702d85a0b015c2b0550800f81e83c06c0d41a0330640c01782e05a0881082003e0780e01b03204808810),(recBits% 11 0x6d1da1b414b295d28a1d43685d0aa1342283505784f05e02d35a4b4546a8c516a294428750a5b0b51682ac554aa14928e518a28f41e63c8788b816e2d85a8b415229c530a50f81ec3d0680cc1942e85c0b61642c0570ac1001f83e0780d81a0320600bc168220420800f01d03806c0d0190260480800f),(recBits% 11 0x1b4968ed152ca574aa94d0da1942e84d07a0cf0de13c1780b5168ad051ca354628b514a254428750a5a8b49682ac554aa14828e518a28f41e63c05c0b61682a4540a70f61e43c0680ca1782e85b0b41642c0560aa1001f03d0780d81a8340660c41802f05c0b41102003c06c0d0190260480800f),(recBits% 11 0x1b4968ed15a1a594ae94d28a1d43285d09a0f41a82bc4786f09e02d45a4b414728c514a254428750a5b0b49682ae558aa954292520a394628a3d0798f21e22dc5b0b51522a05387c0f61e4338660c81782e05b0b41642c0570ac1541f83d0780d8190310600b81682003e0780e01b0340440800f)]
theorem table19_0 : correct roots z19.1 d19_0 k19_0 = true := by decide +kernel
theorem single19_0 : fast roots z19.1 z19.2 d19_0 k19_0 1 = true := by decide +kernel
def q19_0 := quick z19.1 z19.2 d19_0 k19_0 2
theorem step19_0_0 : (pairRows.take 40).all q19_0 = true := by decide +kernel
theorem step19_0_1 : ((pairRows.drop 40).take 40).all q19_0 = true := by decide +kernel
theorem step19_0_2 : (((pairRows.drop 40).drop 40).take 40).all q19_0 = true := by decide +kernel
theorem step19_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q19_0 = true := by decide +kernel
theorem double19_0 : fast roots z19.1 z19.2 d19_0 k19_0 2 = true := by
  change pairRows.all q19_0 = true
  apply joinRows 40 step19_0_0
  apply joinRows 40 step19_0_1
  apply joinRows 40 step19_0_2
  exact step19_0_3
theorem checked19_0 : check roots z19.1 z19.2 d19_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table19_0 single19_0 double19_0
theorem pass19 : certify roots z19.1 z19.2 d19_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked19_0,Bool.and_self]
  · decide +kernel
theorem ready19 : ready (base roots) (OddTwo.Small.colour z19.1) z19.2 := word lab tri pass19
def batch : Palette := [z16, z17, z18, z19]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready16
  · exact ready17
  · exact ready18
  · exact ready19
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B16

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0xe11a8520a40c2381502604404604c0150aa048490505a06310488909202264148209210e18028850092118228440640c01502902c0540700c), 6)
def d20_0 : Data := ⟨![[(3, 4), (4, 5), (5, 7), (8, 3), (6, 2)], [(7, 1), (6, 0), (5, 2), (8, 5), (1, 4)], [(2, 1), (4, 8), (8, 0), (7, 7), (3, 2)], [(1, 3), (2, 7), (7, 0), (0, 2), (5, 5)]], ![[[72], [20, 72]], [[192], [18, 192], [36, 192]], [[24], [264], [24, 258]], [[3], [6], [6, 33]]]⟩
def k20_0 : Cache := ![(recBits% 11 0xda4b436829652aa5343a85d0aa1341e83505786f09e02d45a6b496828e51aa3145a8a512a2143a862d65a4ab9562aa550a394628a3d0798f01702dc5a8a91502985287c0f61e8340660c81742e05a0b21602a84007e0f81b0350680cc1883005e0b81102104007c0f01d03806c0d0190260480880f),(recBits% 11 0x3692d0da0a594aa94d28a1942e85509a0f419e23c25a8b4d692d151aa3145a8850ea18b616b2d45a0ac1572ac550a494828e5147a0f31e02dc5a8b41522a0530a50f81ec3d0790d019c330650c81742d85a0b21602b8560aa1001f03d0780d41a0330640c41802f05a0841001e03a0700d81a0320440800f),(recBits% 11 0xda4b47686d052ba5143a85d0aa13422833c4784f05e02d45a4b414728c514a2543a8650a5a8b49682b055cab14929051ca31451e83cc780b816e2d85a8a915029c5287b0f41a0338660ba1702d0590ae1541f83e07a0d41a0330640c01702d0440840f81d03806c0d0130240440800f),(recBits% 11 0x1b4768ad0da0a594ae95529a5143a86d0ca1341e83505786f05e02d45a6b456828e51aa2d44a8650a5b0b596a2d0560ab9562a8524a39461e63c4780b716c2d0538a614a1f03d87a0f21e0340670cc1782e05b0b215c2a83f07c0f01b0350680cc1882e05a0881081d03606408810)]
theorem table20_0 : correct roots z20.1 d20_0 k20_0 = true := by decide +kernel
theorem single20_0 : fast roots z20.1 z20.2 d20_0 k20_0 1 = true := by decide +kernel
def q20_0 := quick z20.1 z20.2 d20_0 k20_0 2
theorem step20_0_0 : (pairRows.take 40).all q20_0 = true := by decide +kernel
theorem step20_0_1 : ((pairRows.drop 40).take 40).all q20_0 = true := by decide +kernel
theorem step20_0_2 : (((pairRows.drop 40).drop 40).take 40).all q20_0 = true := by decide +kernel
theorem step20_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q20_0 = true := by decide +kernel
theorem double20_0 : fast roots z20.1 z20.2 d20_0 k20_0 2 = true := by
  change pairRows.all q20_0 = true
  apply joinRows 40 step20_0_0
  apply joinRows 40 step20_0_1
  apply joinRows 40 step20_0_2
  exact step20_0_3
theorem checked20_0 : check roots z20.1 z20.2 d20_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table20_0 single20_0 double20_0
theorem pass20 : certify roots z20.1 z20.2 d20_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked20_0,Bool.and_self]
  · decide +kernel
theorem ready20 : ready (base roots) (OddTwo.Small.colour z20.1) z20.2 := word lab tri pass20
def z21 : ℕ × Shade := ((recBits% 11 0x1c27506a048290320210406604c015120a412810c491020c414820c310a210308520a21282484808c110190310600a81402604a0680a80f), 0)
def d21_0 : Data := ⟨![[(6, 4), (7, 2), (1, 1), (5, 6), (3, 3)], [(6, 6), (2, 5), (8, 2), (1, 3), (4, 1)], [(7, 3), (6, 8), (4, 4), (8, 5), (5, 1)], [(7, 7), (8, 6), (2, 3), (3, 8), (5, 5)]], ![[[130]], [[20], [68]], [[48], [192], [48, 192]], [[12], [288]]]⟩
def k21_0 : Cache := ![(recBits% 11 0xda4b45686d052ba534a28750da1742a84d08a0f419e23c3784b5169ad25a0a3945289510a14b596a2d2560ab955292520a39461e83c8788f01702d85a8b414e2985287b0f41e0340660ca1902f05d0b61682c8580ae1582a83f07c0f41e0350660c81782e05a0881081f03a0700d8190260480800f),(recBits% 11 0x6d25a3b4368295d29a5143a85d0aa1342283505788f0de12d35a4b456828e518a2d4428750ca14b616b2d45a4ab956292520a39461e63c8788f01702dc5b0b415229c530a50f61e43c0670cc1702d85a0b015c2a84007e0f81e0360680c81883005e0b81102003c0740e0190260440800f),(recBits% 11 0x368ad0da0a554a69450ea1942e85509a0d415e23c25a8b4d68a8e51aa3145a8850ea18b616b2d45a0ab9562a8524a414728a3cc780b716c2d45a0a814e2983e07b0f21e0340670ca1902f05d0b61682c8560aa1001f83e07a0f01b0340660c81883005e0b81682204207c0f01d03806c0d0190260480880f),(recBits% 11 0x368ed152ca554a28750da1942a84d08a0f415e1bc2782b5169ad25a2a3946a8c512a2143a862d85a8b49682b055caa954292520a39461e43c4780b716a2d0540a614a1f03d0790f01a0338640bc1742e05b0b015c2b0550800f41a0330640c41782d0440840f81e03a0700d0190260440800f)]
theorem table21_0 : correct roots z21.1 d21_0 k21_0 = true := by decide +kernel
theorem single21_0 : fast roots z21.1 z21.2 d21_0 k21_0 1 = true := by decide +kernel
def q21_0 := quick z21.1 z21.2 d21_0 k21_0 2
theorem step21_0_0 : (pairRows.take 40).all q21_0 = true := by decide +kernel
theorem step21_0_1 : ((pairRows.drop 40).take 40).all q21_0 = true := by decide +kernel
theorem step21_0_2 : (((pairRows.drop 40).drop 40).take 40).all q21_0 = true := by decide +kernel
theorem step21_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q21_0 = true := by decide +kernel
theorem double21_0 : fast roots z21.1 z21.2 d21_0 k21_0 2 = true := by
  change pairRows.all q21_0 = true
  apply joinRows 40 step21_0_0
  apply joinRows 40 step21_0_1
  apply joinRows 40 step21_0_2
  exact step21_0_3
theorem checked21_0 : check roots z21.1 z21.2 d21_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table21_0 single21_0 double21_0
theorem pass21 : certify roots z21.1 z21.2 d21_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked21_0,Bool.and_self]
  · decide +kernel
theorem ready21 : ready (base roots) (OddTwo.Small.colour z21.1) z21.2 := word lab tri pass21
def z22 : ℕ × Shade := ((recBits% 11 0xe12c2350aa042081502604405808c09512a15409050420731262090913186248428610c0140230450880ac1301902c0500700d), 0)
def d22_0 : Data := ⟨![[(7, 5), (8, 8), (2, 7), (5, 1), (6, 6)], [(8, 2), (1, 5), (6, 1), (4, 4), (3, 6)], [(6, 7), (4, 6), (1, 4), (5, 5), (2, 3)], [(3, 5), (0, 1), (5, 6), (7, 3), (8, 4)]], ![[[68], [68, 130]], [[72], [264]], [[36], [17, 36]], [[9], [257], [264]]]⟩
def k22_0 : Cache := ![(recBits% 11 0x3692d15a0a594aa9450ea1b42a84d08a0f415e1bc2782b5169ad25a2a394628b512a214396b2d45a4b41572a8520a394628a3d0790f01702d45a0a914e2985287c0f61e83c8780d01943205e0ba1702d85a0b21602b0550800fc1e83c06c0d41a0320620c01782e05a0881081f03c0740e01a0240440800f),(recBits% 11 0x6d25a3b4568695d29a1d43686509a1141e833c4782f016a2d25a2a3946a8a512a2143a8650a5acb49582ae554aa149290518a28f41e43c4780b816c2d45a0a915029c5307a0f21e0340650c81782e05a0b215c2b05507e0f81e83c06a0d01902f05c0b4110210400740e01b0320480880f),(recBits% 11 0xda4b45686d052ca574aa94d28a1d43685d08a0f41a82bc4786f056a2d35a4b414728d516a2944a8850ea194296c2d65a8b49572ac554a494828e5187a0f21e02d45a0a914e2985287b0f41e0338660c81782e85a0b21602b83f07c0f41e03606a0cc190310600b81682103e0780d81a03204c0900f),(recBits% 11 0x1b47686d052ba554368650ba1541e82bc2782f016a2d25a2b414728c514a2543a852d85acb51692b055cab1552a8524a414728a3d0798f11e02dc5a8b41522a05287c0f41e4340670cc1902f05d0b816c2d0590b015c2a84007e0f81e83606a0d01983005e0881082003e0780e81c03604c0900f)]
theorem table22_0 : correct roots z22.1 d22_0 k22_0 = true := by decide +kernel
theorem single22_0 : fast roots z22.1 z22.2 d22_0 k22_0 1 = true := by decide +kernel
def q22_0 := quick z22.1 z22.2 d22_0 k22_0 2
theorem step22_0_0 : (pairRows.take 40).all q22_0 = true := by decide +kernel
theorem step22_0_1 : ((pairRows.drop 40).take 40).all q22_0 = true := by decide +kernel
theorem step22_0_2 : (((pairRows.drop 40).drop 40).take 40).all q22_0 = true := by decide +kernel
theorem step22_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q22_0 = true := by decide +kernel
theorem double22_0 : fast roots z22.1 z22.2 d22_0 k22_0 2 = true := by
  change pairRows.all q22_0 = true
  apply joinRows 40 step22_0_0
  apply joinRows 40 step22_0_1
  apply joinRows 40 step22_0_2
  exact step22_0_3
theorem checked22_0 : check roots z22.1 z22.2 d22_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table22_0 single22_0 double22_0
theorem pass22 : certify roots z22.1 z22.2 d22_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked22_0,Bool.and_self]
  · decide +kernel
theorem ready22 : ready (base roots) (OddTwo.Small.colour z22.1) z22.2 := word lab tri pass22
def z23 : ℕ × Shade := ((recBits% 11 0xe12c21506414818450861040b80cc0d5024148082904a0840c814c498822444488104184304600870c6148240320620a81281902a0500700c), 7)
def d23_0 : Data := ⟨![[(5, 4), (1, 0), (7, 2), (4, 6), (3, 5)], [(8, 1), (6, 6), (5, 2), (4, 5), (3, 3)], [(8, 3), (7, 0), (2, 1), (5, 5), (6, 4)], [(7, 4), (1, 6), (2, 8), (8, 0), (6, 5)]], ![[[10], [10, 129], [10, 144]], [[288], [24, 288], [144, 288]], [[36], [36, 257]], [[192], [258], [192, 288]]]⟩
def k23_0 : Cache := ![(recBits% 11 0x6d25a2b434ae95529a5143a86d0ca1542684507a0cf11e1bc1780b5168ad051ca354528950ca14b596a2d0560ab9562aa550a494828e518a28f41e43c45c0b716c2a4540a714c1e83c8780d01983285e0b81682c8570aa0f81e83c06a0d01802e05a0881081e03a0700d81a0320480880f),(recBits% 11 0x6d25a3a574aa94d0ea1b43285d09a1141e833c4786f09e02d25a2b414728d518a2d45289510a1d4296b2d45a0ac1572ac550a494828e3d0788f01702dc5a8b41522a0530a50f41e43c0680cc1943205e0b816c2c8570ac1541f83e0780d41a0330640c01702d0440840f81e03806c0d0190260440800f),(recBits% 11 0x3692d15a1a594ae95529a1d4368650ba1141e833c3784f016a2d35a4a3946a8c514a254428750a5acb51682ae554aa14828c5147a0f21e23c05c0b415229c530a50f81ec3d0790f019c328640bc1742d85a0b21602b8550800fc1e83c06a0d0198320620c01782e05a0881081f03c0740e01a0260440800f),(recBits% 11 0x6d25a2b414b295529a5143a85509a0f419e1bc15a8b4d692d151ca3546289510a1cb51692d055caa95429051ca31451e83cc790f11e02e05a8b41522a0530a50f81ec3c8780d019c3285e0ba1702d0590ae1582a84007e0f01b0350680c41802f05c0b41102103c0740e01a0320480880f)]
theorem table23_0 : correct roots z23.1 d23_0 k23_0 = true := by decide +kernel
theorem single23_0 : fast roots z23.1 z23.2 d23_0 k23_0 1 = true := by decide +kernel
def q23_0 := quick z23.1 z23.2 d23_0 k23_0 2
theorem step23_0_0 : (pairRows.take 40).all q23_0 = true := by decide +kernel
theorem step23_0_1 : ((pairRows.drop 40).take 40).all q23_0 = true := by decide +kernel
theorem step23_0_2 : (((pairRows.drop 40).drop 40).take 40).all q23_0 = true := by decide +kernel
theorem step23_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q23_0 = true := by decide +kernel
theorem double23_0 : fast roots z23.1 z23.2 d23_0 k23_0 2 = true := by
  change pairRows.all q23_0 = true
  apply joinRows 40 step23_0_0
  apply joinRows 40 step23_0_1
  apply joinRows 40 step23_0_2
  exact step23_0_3
theorem checked23_0 : check roots z23.1 z23.2 d23_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table23_0 single23_0 double23_0
theorem pass23 : certify roots z23.1 z23.2 d23_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked23_0,Bool.and_self]
  · decide +kernel
theorem ready23 : ready (base roots) (OddTwo.Small.colour z23.1) z23.2 := word lab tri pass23
def batch : Palette := [z20, z21, z22, z23]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready20
  · exact ready21
  · exact ready22
  · exact ready23
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B20

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B24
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

def z24 : ℕ × Shade := ((recBits% 11 0x1a852064042284308205409808c0980b005429092020840a810c5920224444828c2182300490620c21402484808e0c41802a0500980c8160280380680c), 1)
def d24_0 : Data := ⟨![[(6, 3), (8, 5), (4, 0), (1, 4), (2, 8)], [(7, 6), (8, 2), (3, 8), (6, 5), (1, 0)], [(7, 4), (4, 2), (6, 0), (5, 6), (8, 8)], [(0, 6), (3, 0), (7, 8), (2, 7), (5, 5)]], ![[[18], [5, 18]], [[10], [258]], [], [[5], [33], [33, 192]]]⟩
def k24_0 : Cache := ![(recBits% 11 0x3692d1da2a594ae95528a1d43285509a1141e82bc4786f09e0ad45a6b414728c516a2944a8850ea18b616b2d45a4ab9562aa524a414728c3d0798f11e02d85a8b41522a0530a50f81ec3c8780ce1943205e0b61602b05507e0f81e8360680c81882f05c0b41001f03c0700d8190260440800f),(recBits% 11 0x6d25a3b456829652ba5143686509a1141e82bc4784f056a2d25a2a354628b512a2143a862d85a4b41582ac554a494728a3d0798f21e23c05c0b716c2d45a0a814e2985287c0f61e4340670cc1943205d0b816c2d0590b01582a84007e0f41e0330640c41802e05a0841001e03a06c0d0190240440800f),(recBits% 11 0xda2b4368295d2aa534a28650ba1542283d06a0af11e1bc15a8b4d6928e51aa3145a89510a1d4316c2d65a4b41582aa550a494828a3d0790f01702d85a8a914c2943e07a0f01a0338660c81782e85c0b41602b8550800fc1f03d0780d81a8340660c81883005e0b8110210400780e81c0360680c8130240440800f),(recBits% 11 0x1b4768ad0da0a594aa9450ea1b43285d09a1141e833c4782f0169ad15a0a3946a8b514a25442862d85acb51682b0558aa94929051ca30f21e23c05b0b51682a05387c0f61e8340660ca1902f05d0b816c2d0590b01582003e0780d41a0320620c01782204007c0f01b03404c08810)]
theorem table24_0 : correct roots z24.1 d24_0 k24_0 = true := by decide +kernel
theorem single24_0 : fast roots z24.1 z24.2 d24_0 k24_0 1 = true := by decide +kernel
def q24_0 := quick z24.1 z24.2 d24_0 k24_0 2
theorem step24_0_0 : (pairRows.take 40).all q24_0 = true := by decide +kernel
theorem step24_0_1 : ((pairRows.drop 40).take 40).all q24_0 = true := by decide +kernel
theorem step24_0_2 : (((pairRows.drop 40).drop 40).take 40).all q24_0 = true := by decide +kernel
theorem step24_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q24_0 = true := by decide +kernel
theorem double24_0 : fast roots z24.1 z24.2 d24_0 k24_0 2 = true := by
  change pairRows.all q24_0 = true
  apply joinRows 40 step24_0_0
  apply joinRows 40 step24_0_1
  apply joinRows 40 step24_0_2
  exact step24_0_3
theorem checked24_0 : check roots z24.1 z24.2 d24_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table24_0 single24_0 double24_0
theorem pass24 : certify roots z24.1 z24.2 d24_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked24_0,Bool.and_self]
  · decide +kernel
theorem ready24 : ready (base roots) (OddTwo.Small.colour z24.1) z24.2 := word lab tri pass24
def z25 : ℕ × Shade := ((recBits% 11 0x384b08542a835024148184701950a40412821032053144889091320830c488900c21802504908a0c8150290500981201802c0540a00f), 0)
def d25_0 : Data := ⟨![[(8, 2), (4, 4), (6, 5), (7, 8), (5, 7)], [(4, 5), (6, 2), (2, 6), (8, 3), (3, 1)], [(6, 3), (5, 1), (7, 4), (1, 5), (2, 2)], [(5, 5), (0, 3), (8, 1), (7, 7), (1, 2)]], ![[[48]], [[24], [72], [24, 68]], [[6], [36], [130]], [[130], [130, 288]]]⟩
def k25_0 : Cache := ![(recBits% 11 0x1b4768ad0d2ca554a68750da1942e84d08a0ef11e0bc05a8b496828e518a2d4528950ea194296c2d65a4b41582aa550a494828c514790f016e2d85a8b415029c530a50f81ec3d0780d019c330640bc1742e05a0b21602b84007e0f81e0350680cc190310600b8168220420800f81e03806c0d0190260440800f),(recBits% 11 0x6d25a1b414aa94d28a1d43285d0aa1341e83505788f0de13c05a6b4968a8e518a2d45289510a194296b2d0560ab95429051ca28f41e63c8788b816a2d0548a814e2985287a0f21a0338650bc1742d8590b015c1f83d0780d41a0330640c01782e04207c0f01d0380680c8130240440800f),(recBits% 11 0x6d25a3b456829652ba554a69450ea1942e85509a1141a82bc4786f056a2d35a0a3945a89510a194296c2d65a8b49572ac554a494828e3d0798f21e02dc5b0a915029c5287c0f61e83c8670cc1943205e0b816c2d0580ae1582a83f07a0f01b0340660c81882f05c0b41001e03806c0d0190260440800f),(recBits% 11 0x1b4968ed0d2ca574a69450da1742a84d08a0af11e13c1780b5168ad0518a2944a8750a5b0b596a2d25a0ac1572ac554aa1492905147a0f31e43c45c0b716c2a4540a70f81ec3d0780d019c330650c81742e05b0b41602b8550800fc1f03d0780d0198320620c01782103e0780e81b0320480880f)]
theorem table25_0 : correct roots z25.1 d25_0 k25_0 = true := by decide +kernel
theorem single25_0 : fast roots z25.1 z25.2 d25_0 k25_0 1 = true := by decide +kernel
def q25_0 := quick z25.1 z25.2 d25_0 k25_0 2
theorem step25_0_0 : (pairRows.take 40).all q25_0 = true := by decide +kernel
theorem step25_0_1 : ((pairRows.drop 40).take 40).all q25_0 = true := by decide +kernel
theorem step25_0_2 : (((pairRows.drop 40).drop 40).take 40).all q25_0 = true := by decide +kernel
theorem step25_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q25_0 = true := by decide +kernel
theorem double25_0 : fast roots z25.1 z25.2 d25_0 k25_0 2 = true := by
  change pairRows.all q25_0 = true
  apply joinRows 40 step25_0_0
  apply joinRows 40 step25_0_1
  apply joinRows 40 step25_0_2
  exact step25_0_3
theorem checked25_0 : check roots z25.1 z25.2 d25_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table25_0 single25_0 double25_0
theorem pass25 : certify roots z25.1 z25.2 d25_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked25_0,Bool.and_self]
  · decide +kernel
theorem ready25 : ready (base roots) (OddTwo.Small.colour z25.1) z25.2 := word lab tri pass25
def z26 : ℕ × Shade := ((recBits% 11 0x1c2350aa0c8084508202c04604c05802a24168190298a31048c890c310c214420620c218028850094118220300520a01281a0320600b80c), 0)
def d26_0 : Data := ⟨![[(4, 1), (1, 2), (7, 5), (3, 6), (5, 3)], [(6, 3), (7, 1), (8, 8), (1, 6), (5, 2)], [(4, 2), (6, 1), (0, 4), (2, 6), (8, 7)], [(7, 3), (6, 2), (8, 4), (2, 5), (5, 6)]], ![[[10], [10, 17]], [[130], [288], [10, 288]], [[68], [24, 68]], [[68], [68, 129]]]⟩
def k26_0 : Cache := ![(recBits% 11 0x1b4768ad0d2ca534a28750da1942a84507a0d415e23c3782f016a2d35a2a3946a8a512a194296c2d45a4b41582ae558aa954292520a394628a3cc790f116e2d85a8b415029c530a50f81e83c8670cc1942f05d0b81642c0560800f81e8340640c41782d0440841001e03a0700d81a03204c09011),(recBits% 11 0x6d1da0a594ae94d28a1d42e85509a11419e23c3784b5169ad25a0a394528950ea14b616b2d2560ab9562aa524a414728c3cc788f016e2d85a8b415029c530a50f81ec3d0790f01a0338660ca1782e05b0b41642c0570ac1542003f07c0f01b0340660c01782e05a0881001f03c0740e01a03204c0880f),(recBits% 11 0xda3b4568295d2aa534a286d0ca1742a84506a0af0de13c05a8b4d692d151ca354628b514a25432852d85acb51682b0550a494828a3d0798f21e22e05b0b51682a0530a50f61e83c8680cc1942f05d0b61642c0560800f81e03606a0d0198320620c01702003e0780e81a03204c0900f),(recBits% 11 0xda3b4368296529a5143a86d0ba1542684506788f0de12d45a6b4968a8e51aa3145a8850ea18b616b2d45a0ac154292520a39451e63c8788f016c2d45a0a814e2985287c0f61e83c8780d01983285e0ba16c2d0590ae1582a84007c0f41e03606a0d0198310600bc1682204007c0f01d0360680c8130240440800f)]
theorem table26_0 : correct roots z26.1 d26_0 k26_0 = true := by decide +kernel
theorem single26_0 : fast roots z26.1 z26.2 d26_0 k26_0 1 = true := by decide +kernel
def q26_0 := quick z26.1 z26.2 d26_0 k26_0 2
theorem step26_0_0 : (pairRows.take 40).all q26_0 = true := by decide +kernel
theorem step26_0_1 : ((pairRows.drop 40).take 40).all q26_0 = true := by decide +kernel
theorem step26_0_2 : (((pairRows.drop 40).drop 40).take 40).all q26_0 = true := by decide +kernel
theorem step26_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q26_0 = true := by decide +kernel
theorem double26_0 : fast roots z26.1 z26.2 d26_0 k26_0 2 = true := by
  change pairRows.all q26_0 = true
  apply joinRows 40 step26_0_0
  apply joinRows 40 step26_0_1
  apply joinRows 40 step26_0_2
  exact step26_0_3
theorem checked26_0 : check roots z26.1 z26.2 d26_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table26_0 single26_0 double26_0
theorem pass26 : certify roots z26.1 z26.2 d26_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked26_0,Bool.and_self]
  · decide +kernel
theorem ready26 : ready (base roots) (OddTwo.Small.colour z26.1) z26.2 := word lab tri pass26
def z27 : ℕ × Shade := ((recBits% 11 0x708d42a8120210c2081501a02c04604a8950a40414825042072404488891020a410608c0126218420620c2180258450640a8140190300500700d), 1)
def d27_0 : Data := ⟨![[(6, 8), (5, 2), (2, 5), (8, 6), (7, 0)], [(5, 7), (6, 6), (0, 4), (1, 2), (3, 8)], [(2, 6), (3, 2), (8, 0), (4, 4), (7, 5)], [(7, 3), (4, 6), (6, 2), (8, 8), (5, 4)]], ![[[36]], [[3], [3, 24], [3, 36]], [[12], [20], [10, 20]], [[48], [192], [18, 192]]]⟩
def k27_0 : Cache := ![(recBits% 11 0xda4b456829652aa534a28750ca1742a84d07a0d415e1bc2782b4d692d15a0a354628b514a2143a862d85acb51692b055caa94929051ca30f41e63c8780b816e2a4540a50f81ec3d0790f019c328640bc1742e05b0b21602b8550800fc1e83c06c0d4198320600bc1702d0440840f81e03a0700d0190260440800f),(recBits% 11 0x1b4968ed15a1a574aa94d28a1d42e85509a11419e23c3780b5169ad25a2b414728c516a21432852d65a8b41582ae558a494828a3d0798f21e22dc5b0b51522a05307b0f41e4340670cc1943205c0b61682c8560aa0fc1e83c0680cc1903005c0b41102003e0780e81c0340640980f),(recBits% 11 0xda4b47686d052ca574a28750ba1542684506a0af09e0bc05a4b456828d518a2d4528850ea194296c2d65a8b41582ae558aa94929051ca31451e83c8788f01702dc5b0b515029c530a50f81e83c0680ca1782e05b0b41642b8550800f81a8340640c41802d0440841001f03a0700d81a02604808810),(recBits% 11 0x6d15a1b414b295529a1942e85509a0f41a82bc3782b5169ad251ca354628b512a1d4316c2d65a4b41582ae554aa149290518798f216c2d45a0a814e2985287c0f61e83c0680ce1983205e0b81682c8580aa0fc1f03d0780d81a8340660c81883005e0b8168220420800f81d03806c0d0190260480880f)]
theorem table27_0 : correct roots z27.1 d27_0 k27_0 = true := by decide +kernel
theorem single27_0 : fast roots z27.1 z27.2 d27_0 k27_0 1 = true := by decide +kernel
def q27_0 := quick z27.1 z27.2 d27_0 k27_0 2
theorem step27_0_0 : (pairRows.take 40).all q27_0 = true := by decide +kernel
theorem step27_0_1 : ((pairRows.drop 40).take 40).all q27_0 = true := by decide +kernel
theorem step27_0_2 : (((pairRows.drop 40).drop 40).take 40).all q27_0 = true := by decide +kernel
theorem step27_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q27_0 = true := by decide +kernel
theorem double27_0 : fast roots z27.1 z27.2 d27_0 k27_0 2 = true := by
  change pairRows.all q27_0 = true
  apply joinRows 40 step27_0_0
  apply joinRows 40 step27_0_1
  apply joinRows 40 step27_0_2
  exact step27_0_3
theorem checked27_0 : check roots z27.1 z27.2 d27_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table27_0 single27_0 double27_0
theorem pass27 : certify roots z27.1 z27.2 d27_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked27_0,Bool.and_self]
  · decide +kernel
theorem ready27 : ready (base roots) (OddTwo.Small.colour z27.1) z27.2 := word lab tri pass27
def batch : Palette := [z24, z25, z26, z27]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready24
  · exact ready25
  · exact ready26
  · exact ready27
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B24

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B28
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

def z28 : ℕ × Shade := ((recBits% 11 0x384a40c2284308205c05808c05802a25429050520941081cc518824244c830c118024043085108188290510a0120230440640c0148280480640700d), 2)
def d28_0 : Data := ⟨![[(7, 0), (4, 8), (8, 5), (2, 6), (6, 7)], [(5, 4), (1, 0), (2, 3), (7, 1), (8, 6)], [(4, 6), (7, 5), (3, 8), (6, 1), (5, 0)], [(6, 6), (8, 1), (3, 0), (5, 8), (1, 4)]], ![[[20], [68]], [[36], [3, 36], [36, 258]], [], [[258]]]⟩
def k28_0 : Cache := ![(recBits% 11 0xda4b47686d052ba534a28750da1542684506a0af0de13c15a8b4d6928d518a2d44a8850e5acb51692d0558aa14828e518a28f41e63c8780b816c2d45a0a814e2985287c0f61e83c0660c81782e85c0b41642c0550800f41e03606a0d0198320620c01782e05a0881001f03c0740d81a0260440800f),(recBits% 11 0xda3b4568695d2aa534a286d0ca1542283505788f05e02d45a4b456828e518a2944a8750ca14b616b2d45a4b41582ae554aa14929051ca30f41e63c45c0b51522a0538a60f81ec3d0790d019c328640bc1702d0590b015c2b0550800fc1e83c06c0d41903105e0b8168220420780e81c0320480880f),(recBits% 11 0x6d1da2b436829652ba534a28750da1742a84d08a0f41a82bc4784f016a2d35a4a3946a8c514a25442852d85a4b41582aa550a494728c514798f21e22d85a8b415029c530a50f81ec3c8680ce1983285e0b816c2c8580ae1001f83c06c0d4198320620b8168220420800f81e03806c0d01902604808810),(recBits% 11 0x6d25a2b414b295d28a1942a84d08a0f415e23c3784f056a2d35a4b456828d518a2d4528950ea194296c2d65a4ac1562aa520a39461e83c8788f01702d85a0a914e2985287b0f21e0340670cc1943205d0b81682c8580ae1582a84007e0f41e0350660c81883005a0841001f03c0740e01a03204808810)]
theorem table28_0 : correct roots z28.1 d28_0 k28_0 = true := by decide +kernel
theorem single28_0 : fast roots z28.1 z28.2 d28_0 k28_0 1 = true := by decide +kernel
def q28_0 := quick z28.1 z28.2 d28_0 k28_0 2
theorem step28_0_0 : (pairRows.take 40).all q28_0 = true := by decide +kernel
theorem step28_0_1 : ((pairRows.drop 40).take 40).all q28_0 = true := by decide +kernel
theorem step28_0_2 : (((pairRows.drop 40).drop 40).take 40).all q28_0 = true := by decide +kernel
theorem step28_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q28_0 = true := by decide +kernel
theorem double28_0 : fast roots z28.1 z28.2 d28_0 k28_0 2 = true := by
  change pairRows.all q28_0 = true
  apply joinRows 40 step28_0_0
  apply joinRows 40 step28_0_1
  apply joinRows 40 step28_0_2
  exact step28_0_3
theorem checked28_0 : check roots z28.1 z28.2 d28_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table28_0 single28_0 double28_0
theorem pass28 : certify roots z28.1 z28.2 d28_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked28_0,Bool.and_self]
  · decide +kernel
theorem ready28 : ready (base roots) (OddTwo.Small.colour z28.1) z28.2 := word lab tri pass28
def z29 : ℕ × Shade := ((recBits% 11 0x384b08e10a8720611406808c0980a42412815021893104848911020c3086089010e1802504808a0c41802a052098128240340580a80c), 2)
def d29_0 : Data := ⟨![[(5, 4), (1, 7), (8, 1), (3, 5), (7, 8)], [(7, 5), (6, 0), (5, 7), (8, 6), (3, 8)], [(4, 7), (2, 8), (6, 1), (0, 0), (8, 3)], [(1, 8), (4, 3), (7, 1), (6, 7), (5, 5)]], ![[[264]], [[192], [9, 192], [33, 192]], [[20]], [[18], [18, 192]]]⟩
def k29_0 : Cache := ![(recBits% 11 0x1b4968ed0d2ca5343a86d0aa1341a82bc3784f05e02d35a4b4546a8c514a2143a8650a5b0b51692d0560ab1552a8524a414728c3d0798f21e22e05b8b515029c5307c0f21e0340670cc1943205e0b81682c8580ae1582a84007c0f41e0360680c81882f05a0881082003a0700d81a03204c0900f),(recBits% 11 0x3692d0da0a554a69450ea1942a84d07a0cf11e12d45a6b4968a8e51aa3145a89510a1d4316b2d45a0ac1572ac524a414728a3d0788f01702dc5a8b41502985287b0f41e43c0680ce1983205e0ba1702d8590b015c2b05507e0f81e83c0680cc1903005c0b41102104007c0f01d0360680c8130240440800f),(recBits% 11 0x368ed15a1b414ae95529a5143285d0aa0f41a82bc4786f05e02d45a6b4968a8e51aa3145a8a50ea194296c2d65a4b41582ae550a494628a3d0798f21e22e05b8b415229c5287c0f61e4340660bc1742e05b0b215c2b03f07c0f01b0350680cc1903105e0b8110210400780e81b03204c0800f),(recBits% 11 0x6d1da2b436829652ba554a69450ea1b43285d08a0f41a82bc4782f016a2d35a0a3946a8b512a214296c2d45a4b41562aa550a494728c514798f21e02dc5a8b415029c5307c0f61e0340670cc1902e85c0b21602b8550800fc1f03c06c0d41a0330620bc1702d0440841001f03a0700d81a03204c09010)]
theorem table29_0 : correct roots z29.1 d29_0 k29_0 = true := by decide +kernel
theorem single29_0 : fast roots z29.1 z29.2 d29_0 k29_0 1 = true := by decide +kernel
def q29_0 := quick z29.1 z29.2 d29_0 k29_0 2
theorem step29_0_0 : (pairRows.take 40).all q29_0 = true := by decide +kernel
theorem step29_0_1 : ((pairRows.drop 40).take 40).all q29_0 = true := by decide +kernel
theorem step29_0_2 : (((pairRows.drop 40).drop 40).take 40).all q29_0 = true := by decide +kernel
theorem step29_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q29_0 = true := by decide +kernel
theorem double29_0 : fast roots z29.1 z29.2 d29_0 k29_0 2 = true := by
  change pairRows.all q29_0 = true
  apply joinRows 40 step29_0_0
  apply joinRows 40 step29_0_1
  apply joinRows 40 step29_0_2
  exact step29_0_3
theorem checked29_0 : check roots z29.1 z29.2 d29_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table29_0 single29_0 double29_0
theorem pass29 : certify roots z29.1 z29.2 d29_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked29_0,Bool.and_self]
  · decide +kernel
theorem ready29 : ready (base roots) (OddTwo.Small.colour z29.1) z29.2 := word lab tri pass29
def z30 : ℕ × Shade := ((recBits% 11 0x1c2350aa04829032020440680aa8950a4148082d0318a2444849011020e30049863092118228440620c0150280480680c81802c0500680c), 0)
def d30_0 : Data := ⟨![[(6, 3), (7, 7), (4, 6), (3, 2), (8, 4)], [(3, 4), (1, 6), (5, 3), (6, 2), (8, 8)], [(5, 5), (6, 6), (7, 1), (0, 2), (2, 4)], [(5, 2), (4, 4), (8, 3), (7, 5), (2, 6)]], ![[[72], [144], [72, 257]], [], [[5], [68], [129]], [[144], [36, 144]]]⟩
def k30_0 : Cache := ![(recBits% 11 0x6d1da2b414aa94d28a1b43285d0aa1141a82bc4786f096a2d351ca354628a510a1d4296c2d4560ab9562aa524a414728c3d0798f11e02e05b8b616a2d0548a814e2985287c0f21e0340670ca1902f05b0b41642c0550800f81e8360680cc1903105e0b8168220420800f01d03806c0d01902604808810),(recBits% 11 0x6d1da1b414ae95529a1b43285508a0f415e23c2782f016a2d35a2b4146a8c514a254428750c5b0b51692b0558aa95428e518a28f41e63c4780b716a2d0548a814c2943d87a0f21a0338660ca1902f05c0b41642c0570ac1542003f07a0d81a8340620c01782e0440841001e03a0700d81a03204c0900f),(recBits% 11 0xda4b4768ad0d2ca574aa94d28a1d43685d0aa1341e82bc4786f016a2d35a2b414728d516a29432852d85acb51682ae550a494728a3d0798f116e2d85a8a914e2983e07b0f41e43c0670cc1943205e0b816c2d0590ae1582a83f07c0f41e03606a0d01983105c0b41082003e0780d81a0260440800f),(recBits% 11 0x1b4968ed0d2ca574a69450ea1b42e85508a0d415e23c2782f016a2d051ca3145a8a512a1d4296c2d65a8b49682ae558aa954292520a394628a3d0798f216e2d85a8a915029c5307c0f61e83c0670cc1902f05d0b81642c0570aa0fc1e83c06c0d0198320620c01782e05a0841001f03c06c0d0190260480800f)]
theorem table30_0 : correct roots z30.1 d30_0 k30_0 = true := by decide +kernel
theorem single30_0 : fast roots z30.1 z30.2 d30_0 k30_0 1 = true := by decide +kernel
def q30_0 := quick z30.1 z30.2 d30_0 k30_0 2
theorem step30_0_0 : (pairRows.take 40).all q30_0 = true := by decide +kernel
theorem step30_0_1 : ((pairRows.drop 40).take 40).all q30_0 = true := by decide +kernel
theorem step30_0_2 : (((pairRows.drop 40).drop 40).take 40).all q30_0 = true := by decide +kernel
theorem step30_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q30_0 = true := by decide +kernel
theorem double30_0 : fast roots z30.1 z30.2 d30_0 k30_0 2 = true := by
  change pairRows.all q30_0 = true
  apply joinRows 40 step30_0_0
  apply joinRows 40 step30_0_1
  apply joinRows 40 step30_0_2
  exact step30_0_3
theorem checked30_0 : check roots z30.1 z30.2 d30_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table30_0 single30_0 double30_0
theorem pass30 : certify roots z30.1 z30.2 d30_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked30_0,Bool.and_self]
  · decide +kernel
theorem ready30 : ready (base roots) (OddTwo.Small.colour z30.1) z30.2 := word lab tri pass30
def z31 : ℕ × Shade := ((recBits% 11 0xe12c23842a154090520610c0b602a812124140c6289092020c4146089112021c31852094124240450880c81802a052098128240320500700c), 2)
def d31_0 : Data := ⟨![[(8, 1), (5, 0), (7, 5), (6, 8), (1, 3)], [(3, 4), (5, 7), (8, 3), (7, 8), (4, 1)], [(2, 6), (3, 0), (1, 1), (6, 7), (8, 4)], [(7, 3), (2, 8), (6, 1), (5, 5), (4, 0)]], ![[[130], [258]], [[24], [24, 36], [24, 288]], [[10], [68], [68, 258]], [[36], [68]]]⟩
def k31_0 : Cache := ![(recBits% 11 0x6d25a3b454b295d2aa5343285d09a1141de23c1780b5169ad15a0a3545289510a194296a2d25a0ac1562a8524a394628a3d0798f21e02dc5b0b415229c5287c0f41e43c0680ce198328640ba1702d85a0b015c2b0550800fc1e83c06a0d0198320620c01782e05a0841001f03c0740e01b0340480800f),(recBits% 11 0xda4b476829652ba5343a85d0aa1342283505788f09e0bc05a4b456828e518a2d4528950ea18b616b2d2560ab9562aa550a494828e518a28f31e43c05c0b71682a4538a50f41e4338660ca1742e05a0b01582a84007e0f81e83606a0d0198310600bc1102104007c0f01c0360680c8130240440800f),(recBits% 11 0x6d1da2b434ae95528a1b42e85508a0f415e23c2782f016a2d35a4b454728d514a2143a8650a5b0b51682b0558a494728c3d0798f21e23c05c0b716c2d4548a814e2985287c0f61e83c0670cc1942f05b0b41642c0570ac1542003f07c0d81a83105e0b41102103e0740e01a0260480800f),(recBits% 11 0x1b4968ad0da0a594ae95529a5143a86d0ca1542283d06a0af11e1bc15a6b4968a8d518a2d44a8850ea18b616b2d255caa149290518a28f21e23c05c0b615229c5287b0f41e0338660c81742e05b0b41602b8560800f81e03606a0d0198320620c01782e05a0881082003c0740e0190260440800f)]
theorem table31_0 : correct roots z31.1 d31_0 k31_0 = true := by decide +kernel
theorem single31_0 : fast roots z31.1 z31.2 d31_0 k31_0 1 = true := by decide +kernel
def q31_0 := quick z31.1 z31.2 d31_0 k31_0 2
theorem step31_0_0 : (pairRows.take 40).all q31_0 = true := by decide +kernel
theorem step31_0_1 : ((pairRows.drop 40).take 40).all q31_0 = true := by decide +kernel
theorem step31_0_2 : (((pairRows.drop 40).drop 40).take 40).all q31_0 = true := by decide +kernel
theorem step31_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q31_0 = true := by decide +kernel
theorem double31_0 : fast roots z31.1 z31.2 d31_0 k31_0 2 = true := by
  change pairRows.all q31_0 = true
  apply joinRows 40 step31_0_0
  apply joinRows 40 step31_0_1
  apply joinRows 40 step31_0_2
  exact step31_0_3
theorem checked31_0 : check roots z31.1 z31.2 d31_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table31_0 single31_0 double31_0
theorem pass31 : certify roots z31.1 z31.2 d31_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked31_0,Bool.and_self]
  · decide +kernel
theorem ready31 : ready (base roots) (OddTwo.Small.colour z31.1) z31.2 := word lab tri pass31
def batch : Palette := [z28, z29, z30, z31]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready28
  · exact ready29
  · exact ready30
  · exact ready31
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B28
