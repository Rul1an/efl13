module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B48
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

def z48 : ℕ × Shade := ((recBits% 11 0x350aa0c8284702a04c0880d01181aa048290104a0631462091112222440828c112424443085108188308600a4140250310540a4128240320600b80c), 2)
def d48_0 : Data := ⟨![[(8, 3), (4, 8), (6, 0), (0, 6), (2, 1)], [(7, 5), (8, 1), (1, 8), (6, 3), (5, 0)], [(6, 1), (5, 3), (7, 7), (3, 5), (1, 0)], [(7, 6), (3, 0), (5, 8), (2, 4), (4, 1)]], ![[[5], [17], [6, 17]], [[192], [192, 288]], [], [[36], [17, 36], [24, 36]]]⟩
def k48_0 : Cache := ![(recBits% 11 0x6d25a3b456869652ba5543a86d0ca1742683d06788f0de02d45a6b494728d518a2d4528950ea194296c2d65a4b41572aa550a494628a3d0798f21e02d85a8b415229c530a50f81ec3d0780ce1983205e0ba1702d0590aa0fc1f03d0780d81a0330640c41782e0420800f81b0320440800f),(recBits% 11 0x1b4768ad052ca574a28750da1542684507788f056a2d25a2a3946a8b512a2143a862d85a8b49682b0558aa95429251ca31451e63c8788f016e2d85a8b415029c530a50f81ec3d0790f01a0338660ca1782e85b0b41602b8560aa1001f83e07a0f01b0350660c81882f05c0b41101f03c0740e01a03204c0900f),(recBits% 11 0xda4b4768ad052ca554a69450da1742a84d07a0d415e23c3782b5169ad051aa2d45289510a194296c2d45a4ac1572aa524a414728c3d0798f21e02e05b8b61682a4540a50f81e43c0680cc1943205d0b816c2d0580ae1582a84007c0f41e0340660c81882f05a0841001e03a0700d81a03204808810),(recBits% 11 0x3692d0da0a594ae9450ea1b43285d0aa1342283d06a0af11e1bc15a6b4968a8e51aa3145a8950ea18b616a2d0560ab1552a8524a414728c514798f11e02e05a8a91502985287b0f41e0330650c81702d85a0b015c2a84007c0f01b0350680c41802f05a0881001f03c0740d0190240440800f)]
theorem table48_0 : correct roots z48.1 d48_0 k48_0 = true := by decide +kernel
theorem single48_0 : fast roots z48.1 z48.2 d48_0 k48_0 1 = true := by decide +kernel
def q48_0 := quick z48.1 z48.2 d48_0 k48_0 2
theorem step48_0_0 : (pairRows.take 40).all q48_0 = true := by decide +kernel
theorem step48_0_1 : ((pairRows.drop 40).take 40).all q48_0 = true := by decide +kernel
theorem step48_0_2 : (((pairRows.drop 40).drop 40).take 40).all q48_0 = true := by decide +kernel
theorem step48_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q48_0 = true := by decide +kernel
theorem double48_0 : fast roots z48.1 z48.2 d48_0 k48_0 2 = true := by
  change pairRows.all q48_0 = true
  apply joinRows 40 step48_0_0
  apply joinRows 40 step48_0_1
  apply joinRows 40 step48_0_2
  exact step48_0_3
theorem checked48_0 : check roots z48.1 z48.2 d48_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table48_0 single48_0 double48_0
theorem pass48 : certify roots z48.1 z48.2 d48_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked48_0,Bool.and_self]
  · decide +kernel
theorem ready48 : ready (base roots) (OddTwo.Small.colour z48.1) z48.2 := word lab tri pass48
def z49 : ℕ × Shade := ((recBits% 11 0x384ea154090102a02b00544a8550242414824c498824244883105184304488860c21802484608a1101802a05009c0d0190300540a00c), 1)
def d49_0 : Data := ⟨![[(1, 8), (8, 3), (3, 6), (5, 0), (0, 5)], [(2, 5), (6, 8), (1, 0), (8, 6), (7, 3)], [(5, 5), (3, 4), (4, 8), (7, 2), (6, 7)], [(7, 5), (5, 8), (6, 0), (2, 6), (8, 7)]], ![[[9], [10], [264]], [[130], [68, 130]], [[72], [144], [48, 72]], []]⟩
def k49_0 : Cache := ![(recBits% 11 0x6d25a2b414b29450ea1b43284507a0af11e1bc2782f016a2d35a4b456828e51aa2d43a8650a5b0b59692d0560ab9562aa550a414628a3d0788f01702d85a8b414e2985287c0f61e0340660ca1902f05d0b816c2c0570ac1542003f07a0f01a8330600b81102104007c0e01b03204808810),(recBits% 11 0x6d25a2b4368296529a5143a85d0aa1341e83505786f09e02d35a4b456828b514a21432852d85acb51682b055cab14928e5147a0f21e23c05c0b716c2d4548a814e2985287b0f41e43c0680ce1942f05d0b61682c8580ae1582a84007e0f81e83606a0cc1883005e0b41102103e0700d81a0260480800f),(recBits% 11 0x1b4968ed15a1a594ae95528a1d4368650aa1341e83505784f05e02d45a0a394628b514a2543a8650a5a8b41572ac550a414728c5147a0f31e22e05b0b51522a05387c0f61e0340670ca1902f05b0b41602b0550800fc1f03c06c0d41a0310600b41082003e0780e81c0360680c8130240440800f),(recBits% 11 0x1b4768ad052ba534a286d0ca1742a84507a0d415e23c3782b5169ad25a2a394628b512a214316c2d65a4b41582aa550a494628a3d0790f01702d85a0a915029c5287c0f61e83c8780d01943205e0ba1702d85a0b015c2b0550800f81e83c06c0d41a0330620c01782d04007c0f01d0360680c8130240440800f)]
theorem table49_0 : correct roots z49.1 d49_0 k49_0 = true := by decide +kernel
theorem single49_0 : fast roots z49.1 z49.2 d49_0 k49_0 1 = true := by decide +kernel
def q49_0 := quick z49.1 z49.2 d49_0 k49_0 2
theorem step49_0_0 : (pairRows.take 40).all q49_0 = true := by decide +kernel
theorem step49_0_1 : ((pairRows.drop 40).take 40).all q49_0 = true := by decide +kernel
theorem step49_0_2 : (((pairRows.drop 40).drop 40).take 40).all q49_0 = true := by decide +kernel
theorem step49_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q49_0 = true := by decide +kernel
theorem double49_0 : fast roots z49.1 z49.2 d49_0 k49_0 2 = true := by
  change pairRows.all q49_0 = true
  apply joinRows 40 step49_0_0
  apply joinRows 40 step49_0_1
  apply joinRows 40 step49_0_2
  exact step49_0_3
theorem checked49_0 : check roots z49.1 z49.2 d49_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table49_0 single49_0 double49_0
theorem pass49 : certify roots z49.1 z49.2 d49_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked49_0,Bool.and_self]
  · decide +kernel
theorem ready49 : ready (base roots) (OddTwo.Small.colour z49.1) z49.2 := word lab tri pass49
def z50 : ℕ × Shade := ((recBits% 11 0x1c2350aa0c8290320211420817019812a04868290420640a4889092022444082904184244480870c214828850092120230440660a80d0190280380680c), 4)
def d50_0 : Data := ⟨![[(4, 0), (5, 6), (6, 1), (0, 2), (7, 3)], [(3, 3), (1, 1), (8, 0), (6, 8), (5, 2)], [(1, 2), (7, 0), (5, 5), (3, 6), (8, 1)], [(4, 1), (7, 7), (6, 2), (8, 3), (2, 0)]], ![[[65], [129]], [[258], [24, 258], [36, 258]], [[130], [264]], [[20], [20, 65]]]⟩
def k50_0 : Cache := ![(recBits% 11 0x6d25a3b456829652ba554a69450ea1b43285d0aa1341e83505786f05e02d35a4b4546a8c516a2943a852d85acb49682b055caa95428c5147a0f31e42dc5b0b415229c5287c0f41e4340670cc1942e85c0b61642b8560800fc1f03d0780d81a8340660c81882f05c0881082003c0740d0190260440800f),(recBits% 11 0x6d1da1b414b295d29a1d42a84d08a0d415e23c2782f016a2d25a2b414728d518a2944a8850ea194296c2d45a4ac1562aa550a494728c3cc790f11e02dc5b0b514e2985287b0f41e4340670cc1943205e0ba1702c8580ae1582a84007c0f41b0350680c41802e0440841001e03a0700d8190260480880f),(recBits% 11 0x368ed0da0a534a286d0ca1742283d06a0af11e1bc2780b5169ad25a0a3946a8950ea14b616a2d25a0ac1572aa550a494828e518a28f41e63c4780b816e2d45a0a91502985287c0f41e4340670cc1943205e0ba1702d8590b01582a84007c0f41e0360680cc1882f05a0881001f03806c0d01902604808810),(recBits% 11 0x6d25a2b414b295529a5143a8650ba1542683d06a0af11e1bc05a8b4d6928e51aa3145289510a1d4296c2d65a0ab9552a8524a31451e83cc790f116c2d45a0a915029c530a50f81ec3c8670cc1782e05b0b21602b85607e0f81e83c06c0d41a0330640c01782e05a0841001f03c0700d81a0260480880f)]
theorem table50_0 : correct roots z50.1 d50_0 k50_0 = true := by decide +kernel
theorem single50_0 : fast roots z50.1 z50.2 d50_0 k50_0 1 = true := by decide +kernel
def q50_0 := quick z50.1 z50.2 d50_0 k50_0 2
theorem step50_0_0 : (pairRows.take 40).all q50_0 = true := by decide +kernel
theorem step50_0_1 : ((pairRows.drop 40).take 40).all q50_0 = true := by decide +kernel
theorem step50_0_2 : (((pairRows.drop 40).drop 40).take 40).all q50_0 = true := by decide +kernel
theorem step50_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q50_0 = true := by decide +kernel
theorem double50_0 : fast roots z50.1 z50.2 d50_0 k50_0 2 = true := by
  change pairRows.all q50_0 = true
  apply joinRows 40 step50_0_0
  apply joinRows 40 step50_0_1
  apply joinRows 40 step50_0_2
  exact step50_0_3
theorem checked50_0 : check roots z50.1 z50.2 d50_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table50_0 single50_0 double50_0
theorem pass50 : certify roots z50.1 z50.2 d50_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked50_0,Bool.and_self]
  · decide +kernel
theorem ready50 : ready (base roots) (OddTwo.Small.colour z50.1) z50.2 := word lab tri pass50
def z51 : ℕ × Shade := ((recBits% 11 0x709610a85506a042184102a04c07606a8950a0840a6249011122030848085108188300520a2124240440660980d01602a0500700c), 0)
def d51_0 : Data := ⟨![[(6, 4), (0, 6), (4, 2), (3, 7), (5, 8)], [(7, 3), (1, 7), (6, 6), (3, 2), (8, 4)], [(8, 2), (5, 7), (1, 8), (7, 4), (6, 5)], [(4, 8), (5, 5), (8, 1), (2, 2), (7, 7)]], ![[[9], [48], [5, 48]], [[258], [264], [129, 258]], [[192]], [[36], [36, 192]]]⟩
def k51_0 : Cache := ![(recBits% 11 0x6d1da2b436829652aa534a28750da1942a84507a0af0de13c15a8b4d68ad051ca354628b514a25442852d85a8b49582ae558aa94929051c798f116e2d85a8b415029c5287c0f21e0340670c81782e85b0b41642c05507c0f41e0360680cc1903105e0881082003e0740d8190260480880f),(recBits% 11 0xda3b45686d052aa5343685508a0f41a82bc4786f056a2d35a4b454728d518a2543a862d85a4b41582ae554a494828c514798f21e23c05c0b716c2d45a0a915029c5307c0f41e43c0680ce1943205e0ba1702c8580ae1582a84007c0f41e0360680c81782e05a0841001e03a0700d8190260480880f),(recBits% 11 0x1b4968ed152ca574aa94d0ea1b42e84d08a0cf05e02d45a4b456828e516a2944a8750c5acb51692d055cab1552a8520a394628a3d0790f01702dc5b0b41522a0538a50f61e83c8780d019c330650c81782e85b0b41642c0570ac1542003f07a0f01b0350660c81882f05c0b41101f03c0740e01b0320480800f),(recBits% 11 0xda4b476829652ba534a28750da1742a84d08a0cf0de13c15a6b4968a8d516a2943a8650a5b0b59692d0560ab1552a8524a414728c5147a0f31e42e05a0a915029c5287c0f61e8340660ca1782e85c0b61642c0560800f81e83606a0d0198320620c01782e05a0881001f03c06c0d0190260480880f)]
theorem table51_0 : correct roots z51.1 d51_0 k51_0 = true := by decide +kernel
theorem single51_0 : fast roots z51.1 z51.2 d51_0 k51_0 1 = true := by decide +kernel
def q51_0 := quick z51.1 z51.2 d51_0 k51_0 2
theorem step51_0_0 : (pairRows.take 40).all q51_0 = true := by decide +kernel
theorem step51_0_1 : ((pairRows.drop 40).take 40).all q51_0 = true := by decide +kernel
theorem step51_0_2 : (((pairRows.drop 40).drop 40).take 40).all q51_0 = true := by decide +kernel
theorem step51_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q51_0 = true := by decide +kernel
theorem double51_0 : fast roots z51.1 z51.2 d51_0 k51_0 2 = true := by
  change pairRows.all q51_0 = true
  apply joinRows 40 step51_0_0
  apply joinRows 40 step51_0_1
  apply joinRows 40 step51_0_2
  exact step51_0_3
theorem checked51_0 : check roots z51.1 z51.2 d51_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table51_0 single51_0 double51_0
theorem pass51 : certify roots z51.1 z51.2 d51_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked51_0,Bool.and_self]
  · decide +kernel
theorem ready51 : ready (base roots) (OddTwo.Small.colour z51.1) z51.2 := word lab tri pass51
def batch : Palette := [z48, z49, z50, z51]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready48
  · exact ready49
  · exact ready50
  · exact ready51
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B48

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B52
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

def z52 : ℕ × Shade := ((recBits% 11 0x1c2584708542a810860540980ec05802a04849050498b2444488890418224448086108188308600a4114220320600a41402604a0600a80e), 2)
def d52_0 : Data := ⟨![[(5, 7), (2, 8), (8, 1), (6, 0), (7, 4)], [(6, 7), (1, 5), (5, 6), (4, 8), (2, 0)], [(8, 4), (0, 7), (7, 5), (3, 8), (4, 1)], [(7, 8), (3, 0), (8, 3), (1, 7), (5, 4)]], ![[[288], [20, 288]], [[18], [68], [18, 68]], [[24], [257], [144, 257]], [[10], [288]]]⟩
def k52_0 : Cache := ![(recBits% 11 0x1b496869652ba534a28750da1742a84d08a0af09e0bc05a6b4968ad051aa3145a8a50ea194296a2d25a0ac1562a8524a31451e83cc790f11702dc5b0a915029c5307c0f61e83c8670cc1902f05c0b61682c8580ae1582a84007e0f81e03606a0d0198320620c01782e05a0881081e03a0700d8190240440800f),(recBits% 11 0x368ed0da0a594ae95529a5143a86d0aa1341e83505788f0de13c15a8b456828e51aa314528850ea194296c2d65a8b49572aa524a414728c3d0788f016e2d45a0a91502943e07a0f2198328640b81682c8570ac1541f83e0780d81a8340640c41802e05a0841001e03806c0d0190260480880f),(recBits% 11 0x3692d1da2b434b295529a1d4368650ba1341de23c3782f0169ad15a0a3946a8b514a25442852d85a8b49582ae558aa95429051ca28f31e43c4780b816e2d85a8b41522a05287a0f019c330650ba1702d85a0b015c2a84007a0f01b0340660c81882f05a0841001f03c0740e01b03204c09011),(recBits% 11 0x1b476829652ba5143a85d0aa13422833c4786f056a2d35a4b454728c516a25442872d65a8b41582ae558aa954292520a394628a3cc790f11e02dc5a8b415029c530a50f81e83c0670cc1943205e0b81682c8580ac1542003f07c0f01b0320620c01782d0440800f81e03a0700d81a0320440800f)]
theorem table52_0 : correct roots z52.1 d52_0 k52_0 = true := by decide +kernel
theorem single52_0 : fast roots z52.1 z52.2 d52_0 k52_0 1 = true := by decide +kernel
def q52_0 := quick z52.1 z52.2 d52_0 k52_0 2
theorem step52_0_0 : (pairRows.take 40).all q52_0 = true := by decide +kernel
theorem step52_0_1 : ((pairRows.drop 40).take 40).all q52_0 = true := by decide +kernel
theorem step52_0_2 : (((pairRows.drop 40).drop 40).take 40).all q52_0 = true := by decide +kernel
theorem step52_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q52_0 = true := by decide +kernel
theorem double52_0 : fast roots z52.1 z52.2 d52_0 k52_0 2 = true := by
  change pairRows.all q52_0 = true
  apply joinRows 40 step52_0_0
  apply joinRows 40 step52_0_1
  apply joinRows 40 step52_0_2
  exact step52_0_3
theorem checked52_0 : check roots z52.1 z52.2 d52_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table52_0 single52_0 double52_0
theorem pass52 : certify roots z52.1 z52.2 d52_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked52_0,Bool.and_self]
  · decide +kernel
theorem ready52 : ready (base roots) (OddTwo.Small.colour z52.1) z52.2 := word lab tri pass52
def z53 : ℕ × Shade := ((recBits% 11 0x350a40c2284302a0440680b0118130154690920209410814c51893104808890718430449090108184300520a2140240320520981201b02a0500700d), 2)
def d53_0 : Data := ⟨![[(3, 0), (2, 1), (7, 4), (4, 8), (5, 3)], [(8, 3), (6, 0), (5, 4), (3, 7), (2, 6)], [(7, 7), (0, 4), (1, 0), (6, 5), (8, 1)], [(7, 1), (6, 3), (5, 0), (1, 4), (8, 8)]], ![[[12], [24], [12, 48]], [[12], [264]], [[257], [258]], [[130]]]⟩
def k53_0 : Cache := ![(recBits% 11 0x1b4768ad0da0a594ae95529a1d4368650ba1542684507a0d415e23c3782f016a2d15a0a3545a8a512a21432852d85acb51582ae558aa14928e518a28f21e23c05b8b61682a0538a50f41e4340660c81782e05a0b215c2b04007e0d81a8340660c41802f05c0881001e03806c0c8130240440800f),(recBits% 11 0xda4b4768695529a1d4368650ba1341e833c3784f016a2d35a4b456828e51aa3145a89510a1d432852d85a8b41572ac550a494828e514798f11e02dc5a8b41522a0530a50f81e83c8660ca1902f05d0b816c2d0590b015c2a83d0780d81a0330640c41782e05a0841001f03c0700d81a0240440800f),(recBits% 11 0x368ed15a1b414ae95529a5142e85508a0ef11e13c15a8b4968a8e51aa2d44a8850e5a8b49682b0558aa95429251ca28f41e63c8788f01702d85a8b415029c5287c0f61e83c8780d019c330650ba16c2d0590b01542003f07c0f01b0350660c81882f05a0881081f03c0740e01b03204c0900f),(recBits% 11 0x1b47686d052ba554a69450ca1742a84507a0d415e23c3784b5169ad25a2a3946289510a1d4316c2d65a8ac1572ac550a414728a3d0798f11e02e05b8b51682a4540a60f81ec3d0780d019c330650c81782e05b0b21602b0550800f81e83c06c0d0198320620c01782e05a0800f81e03a0700d8190260440800f)]
theorem table53_0 : correct roots z53.1 d53_0 k53_0 = true := by decide +kernel
theorem single53_0 : fast roots z53.1 z53.2 d53_0 k53_0 1 = true := by decide +kernel
def q53_0 := quick z53.1 z53.2 d53_0 k53_0 2
theorem step53_0_0 : (pairRows.take 40).all q53_0 = true := by decide +kernel
theorem step53_0_1 : ((pairRows.drop 40).take 40).all q53_0 = true := by decide +kernel
theorem step53_0_2 : (((pairRows.drop 40).drop 40).take 40).all q53_0 = true := by decide +kernel
theorem step53_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q53_0 = true := by decide +kernel
theorem double53_0 : fast roots z53.1 z53.2 d53_0 k53_0 2 = true := by
  change pairRows.all q53_0 = true
  apply joinRows 40 step53_0_0
  apply joinRows 40 step53_0_1
  apply joinRows 40 step53_0_2
  exact step53_0_3
theorem checked53_0 : check roots z53.1 z53.2 d53_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table53_0 single53_0 double53_0
theorem pass53 : certify roots z53.1 z53.2 d53_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked53_0,Bool.and_self]
  · decide +kernel
theorem ready53 : ready (base roots) (OddTwo.Small.colour z53.1) z53.2 := word lab tri pass53
def z54 : ℕ × Shade := ((recBits% 11 0x709611a8708a1040880b01180b005449010498a3126209112120a3046009110818429050094124230450880c0138190300580700c), 0)
def d54_0 : Data := ⟨![[(2, 7), (8, 2), (4, 4), (7, 5), (5, 8)], [(6, 4), (8, 7), (5, 6), (1, 8), (3, 3)], [(6, 5), (2, 8), (0, 6), (7, 7), (8, 4)], [(3, 7), (7, 8), (1, 4), (6, 1), (5, 5)]], ![[[20], [36], [36, 144]], [[72], [72, 258]], [[5], [5, 192]], []]⟩
def k54_0 : Cache := ![(recBits% 11 0x6d1da2b414b295528a1d4368650aa1342283d05788f09e0bc05a8b456828e518a2944a8750ca14b616b2d45a4b41582ae558aa94929051ca28f31e23c05b8b615029c530a50f81ec3c0680ca1782e85b0b41642c0560800fc1f03d06c0d41a0330640c01782e05a0881082003e0740e01a0260440800f),(recBits% 11 0x3692d1da0a574aa9450ea1942a84507a0af0de13c15a8b4d692d15a0a394628b514a254428750ca14b59692b055cab155292520a39461e63c4780b816e2d45a0a91502985287b0f41e43c0680ce198328640bc16c2d0590b015c2a83f07c0f41e0340660c81782e05a0800f81e03a0700d81a0260440800f),(recBits% 11 0x6d1da2b4368295d2aa534368650ba1542283505788f09e0ad45a4b456828e518a2d4528950ca14b616b2d2560ab956292520a30f41e63c8788f01702dc5b0b41522a0530a50f81ec3d0790f01a0338660bc1742d85a0b21582a84007e0f81e03606a0d0198320620c0168220420800f01c03204c09010),(recBits% 11 0x6d1da2b4368295d2aa5343a85d0aa1342283d06a0af11e13c05a8b496828e51aa2944a8850ea14b616a2d2560ab1552a8524a394628a3cc790f11e02dc5b0b516829c530a50f81ec3d0790ce198328640bc1742d85a0b21602b8560800f81e83606a0cc1883005e0881081f03c0740e01a0320480800f)]
theorem table54_0 : correct roots z54.1 d54_0 k54_0 = true := by decide +kernel
theorem single54_0 : fast roots z54.1 z54.2 d54_0 k54_0 1 = true := by decide +kernel
def q54_0 := quick z54.1 z54.2 d54_0 k54_0 2
theorem step54_0_0 : (pairRows.take 40).all q54_0 = true := by decide +kernel
theorem step54_0_1 : ((pairRows.drop 40).take 40).all q54_0 = true := by decide +kernel
theorem step54_0_2 : (((pairRows.drop 40).drop 40).take 40).all q54_0 = true := by decide +kernel
theorem step54_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q54_0 = true := by decide +kernel
theorem double54_0 : fast roots z54.1 z54.2 d54_0 k54_0 2 = true := by
  change pairRows.all q54_0 = true
  apply joinRows 40 step54_0_0
  apply joinRows 40 step54_0_1
  apply joinRows 40 step54_0_2
  exact step54_0_3
theorem checked54_0 : check roots z54.1 z54.2 d54_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table54_0 single54_0 double54_0
theorem pass54 : certify roots z54.1 z54.2 d54_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked54_0,Bool.and_self]
  · decide +kernel
theorem ready54 : ready (base roots) (OddTwo.Small.colour z54.1) z54.2 := word lab tri pass54
def z55 : ℕ × Shade := ((recBits% 11 0x709611a8550240422812c0151a4140c815021893104448309210c214310610c01442804a08e0c01502904a0900d0190300580a00c), 0)
def d55_0 : Data := ⟨![[(1, 8), (6, 6), (0, 2), (5, 7), (7, 5)], [(1, 5), (4, 6), (8, 3), (6, 8), (3, 2)], [(5, 5), (2, 8), (7, 3), (8, 7), (4, 1)], [(6, 7), (5, 2), (3, 5), (7, 4), (8, 8)]], ![[[33], [129], [10, 129]], [[10], [258], [17, 258]], [[20], [288], [20, 288]], [[264], [68, 264]]]⟩
def k55_0 : Cache := ![(recBits% 11 0x1b4968ad0da0a594ae95529a5143a86d0ba1342283505786f09e02d35a2b4146a8c516a194296c2d65a8b41582ae550a494828a3d0790f11e02e05b0b51682a45287c0f41e43c0680ce198328640bc1742e05b0b21602b04007e0f81e83c06c0d41a0310600b81682204007c0e01a03204c09010),(recBits% 11 0xda4b47686d052ba534a286d0ba1342283505788f09e0bc05a6b496828e51aa3145a89510a1d432852d45a4b41562aa550a494728c5147a0f31e43c05c0b716c2d45a0a915029c5287b0f41e0340670c81782e85c0b215c2a83f07c0f41e0350680c01702d0440841001f03a0700d81a02604808810),(recBits% 11 0xda2b434b295529a5143a8650ba1542683d06a0af0de0bc05a6b456828e51aa2d4528950ca14b616b2d45a4b41582ae558aa14929051ca31451e63c8788b816e2d8548a814e2983d0790f019c3205d0b816c2d0580ae1541f83e0780d81a8340660c81883005c0b41102003c0740e01b0240440800f),(recBits% 11 0x6d1da2b414a69450da1942a84507a0d415e23c2782b51692d051ca3145a8a512a1d4316c2d65a4ac1572ac524a39461e83cc790f01702d85a0a915029c5287c0f61e4340670cc1943205e0b816c2d0580ae1582a84007e0f41e03606a0cc190310600b8168220420800f81d0380680c8130240440800f)]
theorem table55_0 : correct roots z55.1 d55_0 k55_0 = true := by decide +kernel
theorem single55_0 : fast roots z55.1 z55.2 d55_0 k55_0 1 = true := by decide +kernel
def q55_0 := quick z55.1 z55.2 d55_0 k55_0 2
theorem step55_0_0 : (pairRows.take 40).all q55_0 = true := by decide +kernel
theorem step55_0_1 : ((pairRows.drop 40).take 40).all q55_0 = true := by decide +kernel
theorem step55_0_2 : (((pairRows.drop 40).drop 40).take 40).all q55_0 = true := by decide +kernel
theorem step55_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q55_0 = true := by decide +kernel
theorem double55_0 : fast roots z55.1 z55.2 d55_0 k55_0 2 = true := by
  change pairRows.all q55_0 = true
  apply joinRows 40 step55_0_0
  apply joinRows 40 step55_0_1
  apply joinRows 40 step55_0_2
  exact step55_0_3
theorem checked55_0 : check roots z55.1 z55.2 d55_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table55_0 single55_0 double55_0
theorem pass55 : certify roots z55.1 z55.2 d55_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked55_0,Bool.and_self]
  · decide +kernel
theorem ready55 : ready (base roots) (OddTwo.Small.colour z55.1) z55.2 := word lab tri pass55
def batch : Palette := [z52, z53, z54, z55]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready52
  · exact ready53
  · exact ready54
  · exact ready55
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B52

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B56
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

def z56 : ℕ × Shade := ((recBits% 11 0x709611c2120210c2081301a02b035449092020840a628c49222424808891020c4106189110a21030850092120230450880c81882a0500900d80e), 1)
def d56_0 : Data := ⟨![[(2, 4), (5, 7), (0, 8), (1, 0), (7, 6)], [(8, 8), (2, 5), (4, 4), (6, 2), (3, 0)], [(1, 7), (6, 4), (5, 0), (8, 5), (7, 3)], [(8, 4), (7, 0), (3, 8), (4, 6), (5, 5)]], ![[[3], [5], [6]], [[24], [6, 24]], [], [[48], [144], [144, 264]]]⟩
def k56_0 : Cache := ![(recBits% 11 0x3692d1da2b414b295d2aa534a28750ca1742a84506a0af0de0bc05a6b4968ad0518a2d4528850ca14b616b2d45a0ac1572ac554a494828c5147a0f31e02e05b8b61522a05287c0f61e83c8780d019c330650bc1702d85a0b21602a83f07c0f41b0340660c81883005c0b41101f03a06809810),(recBits% 11 0x6d25a3b4568695d2aa5343a8650ba1342283d06788f09e0ad45a6b414728d518a2d4528950ea194296a2d25a0ac1562a8524a39451e83cc788b816c2d0548a814e298528790f01a0338640bc1742d85a0b21602b05507e0f81e0350680c81802f05c0b4110210400700d8190260480800f),(recBits% 11 0x3692d0da0a554a69450ea1942e84d07a0d415e1bc2780b4968ad051aa3145a8850ea194296c2d65a8ab9562a8524a39451e83cc788f01702dc5a8b41502985287c0f61e83c8780d019c330650c81742e05b0b21602b8560800fc1f03d0780d81a0330620c01782e05a0881082003e0740e01a03204c09011),(recBits% 11 0x6d1da2b434b295d29a1d4368650ba1341e833c4786f01692d051ca354628a512a2143a852d85acb49682b055cab1552a8520a394628a3c4780b716c2d45a0a814e2985287c0f21e0340660ca1902f05c0b61682c8570ac1542003d0780d4198320620c01702d0440840f81e03a0700d81902604808810)]
theorem table56_0 : correct roots z56.1 d56_0 k56_0 = true := by decide +kernel
theorem single56_0 : fast roots z56.1 z56.2 d56_0 k56_0 1 = true := by decide +kernel
def q56_0 := quick z56.1 z56.2 d56_0 k56_0 2
theorem step56_0_0 : (pairRows.take 40).all q56_0 = true := by decide +kernel
theorem step56_0_1 : ((pairRows.drop 40).take 40).all q56_0 = true := by decide +kernel
theorem step56_0_2 : (((pairRows.drop 40).drop 40).take 40).all q56_0 = true := by decide +kernel
theorem step56_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q56_0 = true := by decide +kernel
theorem double56_0 : fast roots z56.1 z56.2 d56_0 k56_0 2 = true := by
  change pairRows.all q56_0 = true
  apply joinRows 40 step56_0_0
  apply joinRows 40 step56_0_1
  apply joinRows 40 step56_0_2
  exact step56_0_3
theorem checked56_0 : check roots z56.1 z56.2 d56_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table56_0 single56_0 double56_0
theorem pass56 : certify roots z56.1 z56.2 d56_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked56_0,Bool.and_self]
  · decide +kernel
theorem ready56 : ready (base roots) (OddTwo.Small.colour z56.1) z56.2 := word lab tri pass56
def z57 : ℕ × Shade := ((recBits% 11 0x1c258470854090520211c06604c0120a0941081cc512122244083105186244428840c218029050094124190310540a01302504806c0a00d), 2)
def d57_0 : Data := ⟨![[(7, 4), (4, 7), (5, 1), (0, 5), (6, 0)], [(1, 1), (3, 4), (6, 8), (5, 7), (7, 6)], [(1, 7), (2, 4), (8, 3), (5, 6), (3, 1)], [(7, 1), (6, 7), (2, 0), (8, 6), (4, 4)]], ![[[17], [192], [48, 192]], [], [[12], [12, 130], [12, 258]], []]⟩
def k57_0 : Cache := ![(recBits% 11 0xda4b436829652ba554a69450da1942e85509a0f419e13c15a8b4d6928e51aa3145a8950ea18b596a2d25a0ab9562aa550a394628a3d0798f01702dc5a8b41522985287c0f61e83c0680cc1902f05d0b81682b8550800fc1f03d0780d81a0330640c41782d0440841001f03c0740d0190260440800f),(recBits% 11 0x6d25a2b436829652ba5143a86d0ca1742684507a0af0de0bc05a6b4968ad051aa3145a8850ca14b616b2d0560ab9552a8520a31451e83c4780b816c2d45a0a914e2985287c0f61e83c0680ce198328640ba1702d8590b015c2b05507e0f81e03606a0d01882f05a0881081f03a0700d81a02604808810),(recBits% 11 0x1b49686d052ba534a28750da1742684505788f0de13c1780b5169ad25a2b414728d516a254428750ca14b596a2d25a0ac1572a8524a394628a3d0790f11e02e05b0b41522985287b0f21e0340670cc1902f05c0b61642c0570ac1541f03c06a0d01983005e0b8110210400700d81902604808810),(recBits% 11 0x1b4968ad0da0a594aa94d28a1d42e85507a0d415e23c3784b4d692d151ca354628b512a2143a862d85acb51682b055caa14928e514798f21e23c05c0b716a2d0548a814e2985287b0f41e43c0670ca1902e05b0b41602b0550800f41e03606a0d0198320620c01782d0440840f81e03a0700d0130240440800f)]
theorem table57_0 : correct roots z57.1 d57_0 k57_0 = true := by decide +kernel
theorem single57_0 : fast roots z57.1 z57.2 d57_0 k57_0 1 = true := by decide +kernel
def q57_0 := quick z57.1 z57.2 d57_0 k57_0 2
theorem step57_0_0 : (pairRows.take 40).all q57_0 = true := by decide +kernel
theorem step57_0_1 : ((pairRows.drop 40).take 40).all q57_0 = true := by decide +kernel
theorem step57_0_2 : (((pairRows.drop 40).drop 40).take 40).all q57_0 = true := by decide +kernel
theorem step57_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q57_0 = true := by decide +kernel
theorem double57_0 : fast roots z57.1 z57.2 d57_0 k57_0 2 = true := by
  change pairRows.all q57_0 = true
  apply joinRows 40 step57_0_0
  apply joinRows 40 step57_0_1
  apply joinRows 40 step57_0_2
  exact step57_0_3
theorem checked57_0 : check roots z57.1 z57.2 d57_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table57_0 single57_0 double57_0
theorem pass57 : certify roots z57.1 z57.2 d57_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked57_0,Bool.and_self]
  · decide +kernel
theorem ready57 : ready (base roots) (OddTwo.Small.colour z57.1) z57.2 := word lab tri pass57
def z58 : ℕ × Shade := ((recBits% 11 0x709611c2150a10c2081101a0230054690920a053146208891020c4146009210a210310610c0124238310540a41301b0280380680c), 0)
def d58_0 : Data := ⟨![[(7, 3), (4, 5), (8, 8), (1, 4), (5, 6)], [(8, 2), (1, 3), (3, 5), (7, 4), (6, 8)], [(5, 2), (6, 7), (2, 5), (4, 3), (8, 6)], [(3, 1), (5, 7), (7, 5), (6, 2), (2, 6)]], ![[[144], [6, 144], [144, 258]], [[264], [192, 264]], [[68]], [[12], [192], [36, 192]]]⟩
def k58_0 : Cache := ![(recBits% 11 0xda3b436829652ba5343a85d0aa1342282bc4786f09e0ad35a4a394628b512a2143a862d85acb51692d0560ab9562aa520a394628a3cc790f016c2d45a0a814e2983e07b0f41e0340670cc1902f05c0b41642c0550800fc1f03d0780d0198320620bc1702d04407c0f01d03806c0d0190260440800f),(recBits% 11 0xda4b4768ad0d2ca5743a86d0ca13422833c2782f016a2d25a2b414728c514a2543a862d65a4b41572ac550a414728c5147a0f31e43c4780b816c2d45a0a915029c5287c0f61e43c0680ce198328640bc1742e0580ae1582a84007e0f41b0350640c41702d0420800f01d03806c0d0190260480880f),(recBits% 11 0x1b4768ad0d2aa534a286d0ca1742a84506a0af11e1bc2780b4968ad051ca354628b514a254428750c5b0b596a2d0560aa14828e5147a0f21e22e05b8b515229c5307c0f41e0340650c81782e05b0b215c2b0550800fc1e8350680cc190310600bc1702d0440840f81e03a0700d0190260480880f),(recBits% 11 0x3692d1da2b414b295d2aa5343a86d0ca1742684506a0af11e0ad35a2b414728d516a2944a8650a5b0b51692ac554aa14728c5147a0f31e42dc5b0b41522a0538a50f81ec3d0670cc1943205e0b816c2d0590b015c2b05507c0f41a8340660c41802f05c0841001f03c0700d81a0260480880f)]
theorem table58_0 : correct roots z58.1 d58_0 k58_0 = true := by decide +kernel
theorem single58_0 : fast roots z58.1 z58.2 d58_0 k58_0 1 = true := by decide +kernel
def q58_0 := quick z58.1 z58.2 d58_0 k58_0 2
theorem step58_0_0 : (pairRows.take 40).all q58_0 = true := by decide +kernel
theorem step58_0_1 : ((pairRows.drop 40).take 40).all q58_0 = true := by decide +kernel
theorem step58_0_2 : (((pairRows.drop 40).drop 40).take 40).all q58_0 = true := by decide +kernel
theorem step58_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q58_0 = true := by decide +kernel
theorem double58_0 : fast roots z58.1 z58.2 d58_0 k58_0 2 = true := by
  change pairRows.all q58_0 = true
  apply joinRows 40 step58_0_0
  apply joinRows 40 step58_0_1
  apply joinRows 40 step58_0_2
  exact step58_0_3
theorem checked58_0 : check roots z58.1 z58.2 d58_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table58_0 single58_0 double58_0
theorem pass58 : certify roots z58.1 z58.2 d58_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked58_0,Bool.and_self]
  · decide +kernel
theorem ready58 : ready (base roots) (OddTwo.Small.colour z58.1) z58.2 := word lab tri pass58
def z59 : ℕ × Shade := ((recBits% 11 0x708541a812061142184102a0440680ac09802424828250398a2444848310520830c4909110c210308520a0128248480640ac128240320600a80c), 2)
def d59_0 : Data := ⟨![[(1, 0), (0, 4), (7, 3), (5, 1), (8, 8)], [(5, 7), (8, 0), (7, 4), (6, 1), (3, 5)], [(3, 1), (4, 4), (2, 8), (7, 7), (5, 3)], [(8, 4), (4, 1), (1, 6), (2, 7), (6, 8)]], ![[[3], [129]], [[192], [264], [192, 264]], [[12], [48], [48, 264]], [[18]]]⟩
def k59_0 : Cache := ![(recBits% 11 0xda2b4368295d2aa534a286d0ca1742283d05788f0de0bc05a8b4d68ad051ca3545a8850a5b0b596a2d25a0ac1572ac554a494828e514790f11e02e05b0b51682a4538a50f81ec3d0790f01a0338660ca1902f05d0b816c2c8580ae1001f83e0780d41a0330620c01682204207c0e81c03606409811),(recBits% 11 0x3692d1da2a574aa86d0ca1542684507a0af05e02d45a6b456828e51aa2d45289510a194296a2d25a0ac1562a8524a39461e83cc790f11702dc5b0b515029c5307b0f41e43c0670cc1943205e0ba1702d8590b015c2a83f07a0f01a8340660c81802f05c0b41102104007c0f01d03806c0d0190260440800f),(recBits% 11 0x1b4768ad0da0a594aa94d0ea1b43285d0aa1342283d06a0af11e13c1780b51692d051ca3145a8a512a194296c2d65a8b49582ae554aa14928e518a28f31e02dc5a8b415029c530a50f81ec3d0680ce1902f05c0b41642c0570aa1001f83606a0cc1802f05c0840f81e03a0700d01902604808810),(recBits% 11 0x6d25a3b456869652aa5343a86d0ba13422833c3784f05e02d45a6b414728d516a294428750ca14b59692d0558aa95428e518a28f31e43c05c0b51682a4540a714c2943e07b0f41e0340660c81782d0590b015c2a84007c0f41a8330640c41802f05c0b41101f03c0740d81a03204c0900f)]
theorem table59_0 : correct roots z59.1 d59_0 k59_0 = true := by decide +kernel
theorem single59_0 : fast roots z59.1 z59.2 d59_0 k59_0 1 = true := by decide +kernel
def q59_0 := quick z59.1 z59.2 d59_0 k59_0 2
theorem step59_0_0 : (pairRows.take 40).all q59_0 = true := by decide +kernel
theorem step59_0_1 : ((pairRows.drop 40).take 40).all q59_0 = true := by decide +kernel
theorem step59_0_2 : (((pairRows.drop 40).drop 40).take 40).all q59_0 = true := by decide +kernel
theorem step59_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q59_0 = true := by decide +kernel
theorem double59_0 : fast roots z59.1 z59.2 d59_0 k59_0 2 = true := by
  change pairRows.all q59_0 = true
  apply joinRows 40 step59_0_0
  apply joinRows 40 step59_0_1
  apply joinRows 40 step59_0_2
  exact step59_0_3
theorem checked59_0 : check roots z59.1 z59.2 d59_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table59_0 single59_0 double59_0
theorem pass59 : certify roots z59.1 z59.2 d59_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked59_0,Bool.and_self]
  · decide +kernel
theorem ready59 : ready (base roots) (OddTwo.Small.colour z59.1) z59.2 := word lab tri pass59
def batch : Palette := [z56, z57, z58, z59]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready56
  · exact ready57
  · exact ready58
  · exact ready59
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B56

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B60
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

def z60 : ℕ × Shade := ((recBits% 11 0x1c2584708542a8320a1040b80d011812a25409050520940862090911220308608c0122214420610c0128240470660980d01602a0380680c), 4)
def d60_0 : Data := ⟨![[(6, 7), (2, 5), (1, 3), (8, 2), (7, 0)], [(8, 0), (7, 3), (2, 1), (5, 8), (3, 6)], [(5, 6), (8, 3), (6, 8), (0, 2), (4, 1)], [(3, 7), (1, 2), (5, 0), (6, 5), (7, 8)]], ![[[68], [68, 144]], [[12], [264], [33, 264]], [[17], [33]], [[10], [72]]]⟩
def k60_0 : Cache := ![(recBits% 11 0x3692d15a1b414b295529a5143a85d0aa1341e82bc3784f05692d15a0a3545a8a510a1d432852d85a8b49582ae520a39461e83cc790f11702d85a0a91502985287c0f61e43c0670cc1902f05d0b41642c0570ac1542003f07c0f01a8330640c41802f05c0b41102103c0740e01b03204c09010),(recBits% 11 0x3692d15a1a574a68750ca1742684507a0cf11e1bc2780b5169ad25a0a354628a512a214296b2d45a4b41582ae550a494828e5187a0f21e23c05c0b51682a4538a50f61e83c0680ce1942f05d0b816c2d0590ae1582a83d0780d41a0330600bc1702d0440840f81e0380680c8130240440800f),(recBits% 11 0xda4b4768a95d2aa5143a86d0aa1341e82bc4786f05e02d25a2b414728d518a2d43a8650a5b0b49682b055caa14928c514798f21e22e05b0b515229c3d87a0f019c330650c81742e05b0b41582a84007e0f41e03606a0d0198320620bc1702d0440841001f03c0740d81a0260440800f),(recBits% 11 0x3692d1da1b414b295d2aa534368650aa1341e83505784f05e02d35a4b4146a8c514a2143a8650a5b0b51582ac554aa14928c5147a0f31e22e05b8b41522a0530a50f81ec3d0790d019c328640bc1702d0580ae1582a83f07c0f41b0350620c01782e0440841001e03a0700d81a03204c09011)]
theorem table60_0 : correct roots z60.1 d60_0 k60_0 = true := by decide +kernel
theorem single60_0 : fast roots z60.1 z60.2 d60_0 k60_0 1 = true := by decide +kernel
def q60_0 := quick z60.1 z60.2 d60_0 k60_0 2
theorem step60_0_0 : (pairRows.take 40).all q60_0 = true := by decide +kernel
theorem step60_0_1 : ((pairRows.drop 40).take 40).all q60_0 = true := by decide +kernel
theorem step60_0_2 : (((pairRows.drop 40).drop 40).take 40).all q60_0 = true := by decide +kernel
theorem step60_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q60_0 = true := by decide +kernel
theorem double60_0 : fast roots z60.1 z60.2 d60_0 k60_0 2 = true := by
  change pairRows.all q60_0 = true
  apply joinRows 40 step60_0_0
  apply joinRows 40 step60_0_1
  apply joinRows 40 step60_0_2
  exact step60_0_3
theorem checked60_0 : check roots z60.1 z60.2 d60_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table60_0 single60_0 double60_0
theorem pass60 : certify roots z60.1 z60.2 d60_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked60_0,Bool.and_self]
  · decide +kernel
theorem ready60 : ready (base roots) (OddTwo.Small.colour z60.1) z60.2 := word lab tri pass60
def z61 : ℕ × Shade := ((recBits% 11 0xe12c23842a042184102e02b0154682904a0631262091106208308488840c21482884a09011c190300540a41402604a0680a814), 0)
def d61_0 : Data := ⟨![[(3, 1), (5, 7), (7, 3), (8, 4), (6, 8)], [(5, 6), (7, 1), (8, 5), (4, 3), (0, 7)], [(6, 6), (2, 8), (4, 7), (5, 5), (1, 1)], [(7, 5), (6, 7), (2, 1), (8, 6), (1, 2)]], ![[[72], [264]], [[33], [18, 33], [33, 264]], [[18], [20], [20, 33]], [[130], [192], [20, 192]]]⟩
def k61_0 : Cache := ![(recBits% 11 0x1b4968ad052ca5343285d0aa1341e83505786f05e02d45a6b456828e51aa2d4528950ca14b51692ae558aa95429051ca31451e83c8780b816e2d85a0a915029c3e07b0f41e4340670cc1943205e0ba1702d85a0b015c2b0550800fc1f03d06c0d41a0310600bc1702204007c0f01d0380680c8130240440800f),(recBits% 11 0x1b4968ed0d2ca534a28750da1742a84506a0af11e1bc2780b51692d051ca354628850ea14b616b2d45a4b41582ae558aa954290518a28f41e43c45c0b716c2d4540a70f81e83c8780d01983285e0b61682b8560aa1001f83d0780d41a0330640c01782e0440841001f03c06c0d0190240440800f),(recBits% 11 0x1b4968ad0da0a594ae95529a514368650aa1342283d06a0af11e1bc2782b5169ad15a0a354628b512a2143a8650a5b0b596a2d2560ab95629251ca30f41e23c05c0b616829c530a50f81ec3c8780d019c2d85a0b21602a84007c0f01a8330640c41802f05c0841001e03a0700d8190240440800f),(recBits% 11 0x1b4968ad0da0a594aa94d28a1942e85507a0d415e1bc25a8b4d692d1518a2d44a8850ea18b616b2d45a0ac1572a8524a41471e83cc790f11e02dc5a8b41522a0530a50f61e83c8780d01943205d0b816c2c8580ae1582a84007e0f41a8340640c41782e05a0840f81e03a0700d0190240440800f)]
theorem table61_0 : correct roots z61.1 d61_0 k61_0 = true := by decide +kernel
theorem single61_0 : fast roots z61.1 z61.2 d61_0 k61_0 1 = true := by decide +kernel
def q61_0 := quick z61.1 z61.2 d61_0 k61_0 2
theorem step61_0_0 : (pairRows.take 40).all q61_0 = true := by decide +kernel
theorem step61_0_1 : ((pairRows.drop 40).take 40).all q61_0 = true := by decide +kernel
theorem step61_0_2 : (((pairRows.drop 40).drop 40).take 40).all q61_0 = true := by decide +kernel
theorem step61_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q61_0 = true := by decide +kernel
theorem double61_0 : fast roots z61.1 z61.2 d61_0 k61_0 2 = true := by
  change pairRows.all q61_0 = true
  apply joinRows 40 step61_0_0
  apply joinRows 40 step61_0_1
  apply joinRows 40 step61_0_2
  exact step61_0_3
theorem checked61_0 : check roots z61.1 z61.2 d61_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table61_0 single61_0 double61_0
theorem pass61 : certify roots z61.1 z61.2 d61_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked61_0,Bool.and_self]
  · decide +kernel
theorem ready61 : ready (base roots) (OddTwo.Small.colour z61.1) z61.2 := word lab tri pass61
def z62 : ℕ × Shade := ((recBits% 11 0x708e10a8308e0540981101a02302602c015024248082d0298a3124889011318230049091120218310610c0148238310540981281a0300500680c), 5)
def d62_0 : Data := ⟨![[(6, 1), (3, 3), (7, 0), (1, 2), (2, 6)], [(4, 6), (8, 1), (0, 7), (3, 0), (6, 4)], [(7, 4), (5, 2), (8, 6), (2, 0), (1, 1)], [(6, 3), (4, 1), (8, 4), (7, 6), (5, 8)]], ![[[12], [12, 65], [12, 192]], [[9], [24], [65]], [[288], [10, 288], [130, 288]], [[48]]]⟩
def k62_0 : Cache := ![(recBits% 11 0xda4b47686d052ca574aa9450ea1942e85509a1141e83505788f0de0ad45a6b456828e516a2944a8650a5b0b596a2ae558aa9492905187a0f31e43c05b8b616a2d0548a814e2985287c0f61e83c0670cc1943205e0b61682c8580ae1582a83e0780d81a0320600bc1682003e0780e01b03404c0880f),(recBits% 11 0x1b4968ad052ca554a28750da1542684505786f05e02d45a6b4968a8e51aa3145a8a512a21432852d45a4b41572ac554aa14628a3d0798f21e22e05b8b51682a0530a50f81e4338660ca1782e05b0b21602b04007c0f41e0340660c81882e0440841001f03c0740e0190260480800f),(recBits% 11 0x6d25a0a594ae94d28a1b42e85509a1141a82bc4786f09e0ad45a6b4968a8d518a2d44a8850e5b0b596a2d25a0ac1562aa550a494728c5147a0f31e43c05c0b61682a4540a70f81ec3d0790f01a0330650b816c2d0590b015c2b0550800f81e0350680cc1883005c0b41001f03c06c0d0190240440800f),(recBits% 11 0x368ed0da0a574a69450ea1b42e85509a1141a82bc4784f056a2d25a0a3145a8a512a1d432852d85acb51692ae558aa94929051ca30f31e42dc5b0b51682a0530a50f81ec3d0780d019c3205e0ba1702d0580ae1542003f07c0f41e03606a0cc1903105e0b8168220420800f81e03a0700d81902604808810)]
theorem table62_0 : correct roots z62.1 d62_0 k62_0 = true := by decide +kernel
theorem single62_0 : fast roots z62.1 z62.2 d62_0 k62_0 1 = true := by decide +kernel
def q62_0 := quick z62.1 z62.2 d62_0 k62_0 2
theorem step62_0_0 : (pairRows.take 40).all q62_0 = true := by decide +kernel
theorem step62_0_1 : ((pairRows.drop 40).take 40).all q62_0 = true := by decide +kernel
theorem step62_0_2 : (((pairRows.drop 40).drop 40).take 40).all q62_0 = true := by decide +kernel
theorem step62_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q62_0 = true := by decide +kernel
theorem double62_0 : fast roots z62.1 z62.2 d62_0 k62_0 2 = true := by
  change pairRows.all q62_0 = true
  apply joinRows 40 step62_0_0
  apply joinRows 40 step62_0_1
  apply joinRows 40 step62_0_2
  exact step62_0_3
theorem checked62_0 : check roots z62.1 z62.2 d62_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table62_0 single62_0 double62_0
theorem pass62 : certify roots z62.1 z62.2 d62_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked62_0,Bool.and_self]
  · decide +kernel
theorem ready62 : ready (base roots) (OddTwo.Small.colour z62.1) z62.2 := word lab tri pass62
def z63 : ℕ × Shade := ((recBits% 11 0x709611c2150aa0c8190108202b01600a895020a41281cc4923208308480610a21402504808c114220320520a0130250360580a00e), 0)
def d63_0 : Data := ⟨![[(5, 8), (0, 3), (7, 2), (1, 7), (4, 1)], [(5, 6), (6, 7), (4, 8), (7, 1), (8, 4)], [(2, 6), (3, 7), (6, 5), (8, 8), (7, 4)], [(2, 2), (5, 7), (1, 1), (6, 4), (8, 5)]], ![[[17], [129], [18, 129]], [[48], [48, 65], [48, 192]], [[12], [72], [72, 130]], [[36]]]⟩
def k63_0 : Cache := ![(recBits% 11 0x3692d1da2a574aa94d28a1d43285d0aa1342282bc4786f0169ad15a0a3945a8a512a20b616b2d45a4ac1572ac554aa14828e514798f21e22dc5b0b51522a05387b0f21e0338660c81702d85a0ae1542003f07c0f41e0360680c81883005e0b41102003e0740e01b03204c0880f),(recBits% 11 0x6d1da2b434aa94d28a1b43285d0aa1141e83505788f09e02d45a2b414728c516a25432852d85acb41582ae558aa14928e514798f11702d85a8a915029c5307c0f61e43c0680ce1943205e0ba16c2d0590b01541f83e07a0f01b0350680cc190310600bc1702204207c0f01d03806c0d0190240440800f),(recBits% 11 0xda4b45686d052ca554a28750ca1742a84d07a0d415e1bc1780b4d692d15a0a354628b50ea194296c2d0560ab955292520a31451e63c8788f01702dc5b0b51522a0538a614a1f03d87a0f01a0338660ca1782e85b0b41642c0570aa0fc1f03606a0d0190310600bc1102003e0740e01a0240440800f),(recBits% 11 0xda3b4568295d29a5143685d0aa1141e833c4784f05e02d45a6b4968ad051ca3545a8a512a2143a8650a5b0b51692d0560ab155292518a28f41e43c05c0b71522a0538a50f81ec3d0790d019c330650ba16c2d0590b015c2a84007c0f41b0350660c81883005e0b81682204207c0e01b03404c0800f)]
theorem table63_0 : correct roots z63.1 d63_0 k63_0 = true := by decide +kernel
theorem single63_0 : fast roots z63.1 z63.2 d63_0 k63_0 1 = true := by decide +kernel
def q63_0 := quick z63.1 z63.2 d63_0 k63_0 2
theorem step63_0_0 : (pairRows.take 40).all q63_0 = true := by decide +kernel
theorem step63_0_1 : ((pairRows.drop 40).take 40).all q63_0 = true := by decide +kernel
theorem step63_0_2 : (((pairRows.drop 40).drop 40).take 40).all q63_0 = true := by decide +kernel
theorem step63_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q63_0 = true := by decide +kernel
theorem double63_0 : fast roots z63.1 z63.2 d63_0 k63_0 2 = true := by
  change pairRows.all q63_0 = true
  apply joinRows 40 step63_0_0
  apply joinRows 40 step63_0_1
  apply joinRows 40 step63_0_2
  exact step63_0_3
theorem checked63_0 : check roots z63.1 z63.2 d63_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table63_0 single63_0 double63_0
theorem pass63 : certify roots z63.1 z63.2 d63_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked63_0,Bool.and_self]
  · decide +kernel
theorem ready63 : ready (base roots) (OddTwo.Small.colour z63.1) z63.2 := word lab tri pass63
def batch : Palette := [z60, z61, z62, z63]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready60
  · exact ready61
  · exact ready62
  · exact ready63
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B60
