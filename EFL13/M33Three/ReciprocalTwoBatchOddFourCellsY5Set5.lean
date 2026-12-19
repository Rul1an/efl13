module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B80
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

def z80 : ℕ × Shade := ((recBits% 11 0x709610a8708a10c2081101a02b02602a85502414148250418a2444808810620a410610c1124244480861081482504808a110190310520900a80f), 5)
def d80_0 : Data := ⟨![[(1, 3), (6, 0), (4, 7), (7, 1), (5, 8)], [(8, 3), (0, 4), (4, 1), (3, 8), (6, 2)], [(1, 6), (2, 3), (8, 4), (5, 2), (7, 8)], [(2, 8), (5, 1), (8, 2), (6, 3), (7, 4)]], ![[[130], [130, 288]], [[9], [17], [10, 17]], [], [[68], [68, 144]]]⟩
def k80_0 : Cache := ![(recBits% 11 0x368ed15a0a594ae94d28a1d43285d09a1141e83505788f09e02d45a2b414728b512a1d4296c2d65a8b41582ac550a494828a3cc788f016e2d45a0a814e2985287c0f61e0340670ca1902f05d0b61642c0560800fc1f03d0780d81a8340660c41782e05a0881082003a0700d81a03204808810),(recBits% 11 0x3692d1da2b434b295529a1d43685d09a1141de1bc2782f0169ad15a0a3946a8c516a2944a8850ea14b51692d055caa95429051ca28f41e63c4780b816e2d85a8b41522a0538a50f81e43c0680ce1902f05d0b61682c8580800f81e83c0680cc1903105a0881082003e0780e01b03204c0880f),(recBits% 11 0x6d25a1b414b295d29a5143a86d0ba13422833c3784f05692d15a0a354628b510a1d432852d85acb51692d0560ab9562a8524a414728c5147a0f21e22e05b0b415229c530a50f81ec3d0790f01a0338640bc1742e05b0b21602b8550800fc1f0360680cc1883005e0b8168220420800e81b03204808810),(recBits% 11 0xda4b476829652ba534a28750da1542684506a0af09e0bc05a6b456828d518a2d4528850ea194296c2d45a4b41582ac524a394628a3d0798f21e02e05b8b61522a0538a50f81ec3d0790f019c330650bc1742e05b0b41642b8560aa1001f83e07a0d81a8330640c41802f05a0881082003e0740e01a02604808810)]
theorem table80_0 : correct roots z80.1 d80_0 k80_0 = true := by decide +kernel
theorem single80_0 : fast roots z80.1 z80.2 d80_0 k80_0 1 = true := by decide +kernel
def q80_0 := quick z80.1 z80.2 d80_0 k80_0 2
theorem step80_0_0 : (pairRows.take 40).all q80_0 = true := by decide +kernel
theorem step80_0_1 : ((pairRows.drop 40).take 40).all q80_0 = true := by decide +kernel
theorem step80_0_2 : (((pairRows.drop 40).drop 40).take 40).all q80_0 = true := by decide +kernel
theorem step80_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q80_0 = true := by decide +kernel
theorem double80_0 : fast roots z80.1 z80.2 d80_0 k80_0 2 = true := by
  change pairRows.all q80_0 = true
  apply joinRows 40 step80_0_0
  apply joinRows 40 step80_0_1
  apply joinRows 40 step80_0_2
  exact step80_0_3
theorem checked80_0 : check roots z80.1 z80.2 d80_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table80_0 single80_0 double80_0
theorem pass80 : certify roots z80.1 z80.2 d80_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked80_0,Bool.and_self]
  · decide +kernel
theorem ready80 : ready (base roots) (OddTwo.Small.colour z80.1) z80.2 := word lab tri pass80
def z81 : ℕ × Shade := ((recBits% 11 0xe11a855064148084702a03405808c0120a40414825031893104888911020a308498840c214828850090118220300540a41402604a0540a00f), 1)
def d81_0 : Data := ⟨![[(0, 0), (5, 7), (7, 5), (3, 3), (6, 8)], [(8, 0), (7, 7), (3, 5), (2, 4), (5, 2)], [(6, 0), (2, 6), (8, 3), (1, 2), (4, 8)], [(1, 5), (5, 6), (7, 8), (4, 0), (6, 7)]], ![[], [[288], [20, 288], [129, 288]], [[6], [6, 144], [6, 264]], [[130], [20, 130]]]⟩
def k81_0 : Cache := ![(recBits% 11 0x6d25a3b414aa94d28a1d4368650ba1542684507786f05e02d45a2b414728d516a2944a8850c5a8b49682ae554aa14828e5187a0f31e43c05b8b61682a4540a70f81e83c8780d019c330640bc1742e05b0b41642c0560800f81e83c06c0d01903105e0b81102104007c0e81b03404808810),(recBits% 11 0x368ed0d2ca574a68750ca1742684507788f0de13c05a8b4d692d051ca354628a512a1d4296c2d25a0ac1552a8520a394628a3c8788f016c2d45a0a814e2985287b0f21e0340660c81782e85c0b61682c8580ac1542003d0780d81a8320620c01702d0440800f81d0360680c8130240440800f),(recBits% 11 0x1b4968ed0da0a574a69450ea1742a84d08a0d415e23c3784f0569ad15a0a394628a512a2143a8650a5b0b596a2d2560ab95629251ca30f31e43c4780b716c2d0548a814e2985287a0f21e0338660c81702d85a0b015c2b0550800fc1f03c06c0d0198320620c01782d0440800e81c0320440800f),(recBits% 11 0x1b4968ed152ca574a69450ea1b43285d08a0f41a82bc3782f016a2d15a0a3946a89510a194296b2d45a4b41572ac554a414728c5147a0f21e02e05b8b41522a0538a50f81e83c8780cc1943205e0b816c2c8570ac1001f83e07a0f01a8340660c41802f05a0881001f03a0700d81a03204c09010)]
theorem table81_0 : correct roots z81.1 d81_0 k81_0 = true := by decide +kernel
theorem single81_0 : fast roots z81.1 z81.2 d81_0 k81_0 1 = true := by decide +kernel
def q81_0 := quick z81.1 z81.2 d81_0 k81_0 2
theorem step81_0_0 : (pairRows.take 40).all q81_0 = true := by decide +kernel
theorem step81_0_1 : ((pairRows.drop 40).take 40).all q81_0 = true := by decide +kernel
theorem step81_0_2 : (((pairRows.drop 40).drop 40).take 40).all q81_0 = true := by decide +kernel
theorem step81_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q81_0 = true := by decide +kernel
theorem double81_0 : fast roots z81.1 z81.2 d81_0 k81_0 2 = true := by
  change pairRows.all q81_0 = true
  apply joinRows 40 step81_0_0
  apply joinRows 40 step81_0_1
  apply joinRows 40 step81_0_2
  exact step81_0_3
theorem checked81_0 : check roots z81.1 z81.2 d81_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table81_0 single81_0 double81_0
theorem pass81 : certify roots z81.1 z81.2 d81_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked81_0,Bool.and_self]
  · decide +kernel
theorem ready81 : ready (base roots) (OddTwo.Small.colour z81.1) z81.2 := word lab tri pass81
def z82 : ℕ × Shade := ((recBits% 11 0x709611c2150240c2281302203405604c0550aa04148210218b2444849011120a410610c1124240430620c01442804a08a0c81882902e0380680c), 3)
def d82_0 : Data := ⟨![[(3, 1), (5, 0), (4, 8), (7, 2), (2, 4)], [(6, 4), (8, 5), (1, 1), (7, 8), (4, 7)], [(6, 5), (3, 8), (7, 4), (1, 6), (5, 1)], [(5, 7), (6, 0), (0, 5), (2, 1), (8, 8)]], ![[[144], [12, 144], [144, 264]], [[18], [130], [72, 130]], [[130], [192]], [[5], [36], [5, 72]]]⟩
def k82_0 : Cache := ![(recBits% 11 0x6d25a2b414ae95529a1d4368650ba1542684507a0d415e23c2782f016a2d051ca3145a8a512a1d4316c2d65a8b49562aa550a494828e518a28f41e63c05b8b61682a0538a50f81ec3c8670ca1902e85b0b41642b05507e0f81e8360680cc1883005e0841001e0380680c8130240440800f),(recBits% 11 0x6d25a3b456829652ba5543a86d0aa1342283d05788f09e0ad25a2b414728a512a194296b2d45a4ac1572ac554a494828e518798f21e23c05c0b716c2d0548a814e2983d87a0f019c330650c81742d8580ae1582a84007e0f81e83c06c0d4198320620c01782e05a0881081f03c0740d81a0320480800f),(recBits% 11 0x1b4768ad0da0a594ae9450ea1942e85509a0f41a82bc4782b5169ad15a0a3945a8850ca14b616b2d4560ab9562aa524a414728c3c8788f016e2d85a8a814c2943e07b0f41a0338660ca1902f05b0b41642c0570ac1542003e0780d81a0320620c01782d0440800f81e03a0700d8190260440800f),(recBits% 11 0x1b4768ad0d2ba554a69450da1942e85508a0d415e23c3784f016a2d35a4b414728d516a2944a8650a5b0b596a2b0558aa1492905147a0f31e43c45c0b51522a05307c0f61e43c0680cc1943205e0ba1702d85a0b21602b0550800f81e83c06c0d41a0330640c41802d0440800f01a03204c09010)]
theorem table82_0 : correct roots z82.1 d82_0 k82_0 = true := by decide +kernel
theorem single82_0 : fast roots z82.1 z82.2 d82_0 k82_0 1 = true := by decide +kernel
def q82_0 := quick z82.1 z82.2 d82_0 k82_0 2
theorem step82_0_0 : (pairRows.take 40).all q82_0 = true := by decide +kernel
theorem step82_0_1 : ((pairRows.drop 40).take 40).all q82_0 = true := by decide +kernel
theorem step82_0_2 : (((pairRows.drop 40).drop 40).take 40).all q82_0 = true := by decide +kernel
theorem step82_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q82_0 = true := by decide +kernel
theorem double82_0 : fast roots z82.1 z82.2 d82_0 k82_0 2 = true := by
  change pairRows.all q82_0 = true
  apply joinRows 40 step82_0_0
  apply joinRows 40 step82_0_1
  apply joinRows 40 step82_0_2
  exact step82_0_3
theorem checked82_0 : check roots z82.1 z82.2 d82_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table82_0 single82_0 double82_0
theorem pass82 : certify roots z82.1 z82.2 d82_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked82_0,Bool.and_self]
  · decide +kernel
theorem ready82 : ready (base roots) (OddTwo.Small.colour z82.1) z82.2 := word lab tri pass82
def batch : Palette := [z80, z81, z82]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact ready80
  · exact ready81
  · exact ready82
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B80

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y5.B83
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

def z83 : ℕ × Shade := ((recBits% 11 0x384708542a812021142184102a04c0560490920a0b40c8150218924044c83105184304600921222144206109011c190290500981201a0320600a00e), 2)
def d83_0 : Data := ⟨![[(8, 4), (3, 6), (7, 5), (5, 8), (6, 0)], [(5, 5), (4, 4), (6, 3), (0, 0), (8, 8)], [(5, 4), (1, 5), (8, 0), (6, 7), (3, 8)], [(7, 1), (1, 0), (2, 5), (4, 3)]], ![[[192], [36, 192]], [[17], [33]], [[264], [3, 264]], [[5], [6], [10], [18], [20], [130], [144], [5, 10], [6, 144], [9, 18], [12, 18], [18, 36], [18, 68], [20, 72], [20, 129], [20, 130], [20, 192], [20, 288]]]⟩
def d83_1 : Data := ⟨![[(8, 0), (5, 8), (6, 3), (7, 1), (2, 5)], [(5, 5), (8, 8), (1, 0), (4, 4), (3, 6)], [(6, 0), (7, 5), (5, 4), (3, 8), (4, 3)], [(6, 7), (1, 5), (0, 0), (8, 4)]], ![[[68], [288], [68, 288]], [[258], [48, 258]], [[192], [10, 192], [17, 192]], [[3], [6], [9], [65], [129], [192], [258], [264], [3, 48], [3, 68], [3, 72], [3, 264], [9, 192], [129, 258]]]⟩
def k83_0 : Cache := ![(recBits% 11 0x6d25a2b434b295d2aa1d43686509a1141e833c3782b5169ad051ca2d45289510a194296b2d45a0ab1552a8520a39451e83c8788f01702d85a0a914e2985287c0f61e83c0670cc1943205e0ba1702d85a0b215c2b0550800fc1f03606a0d0190310600b41102104007c0f01d03806c0d01902604808810),(recBits% 11 0x1b4768ad0d2ba554a69450da1942e85507a0d415e23c3780b5169ad25a0a354628b514a2543a8650a5b0b59692d055caa954292518a28f41e63c85c0b716c2d4548a60f81ec3d0780d01983205e0ba1702d0570aa1001f83e0780d81a8330640c41782e0440841001f03c0740d81a03204c0880f),(recBits% 11 0x1b4968ed0d29a5143a86d0aa1342283505788f09e0ad45a6b4968ad051aa314528950ea194296a2d25a0ab1552a8524a394628a3d0790f11702dc5b0b51522a0538a60f61e83c8780d019c328640bc1742e05a0b015c2b05507e0f81e8350680c81802f05a0881001e03a0700d81a03204c09011),(recBits% 11 0x6d1da2b434ae95529a514368650aa1141e83505786f09e0ad25a2a354628850ea18b596a2d255caa95429051ca31451e43c4780b716a2d0538a614a1e83c8780c81702b8560aa0fc1e83c0680c81802e05a0840f01c0340480880f)]
theorem table83_0 : correct roots z83.1 d83_0 k83_0 = true := by decide +kernel
theorem single83_0 : fast roots z83.1 z83.2 d83_0 k83_0 1 = true := by decide +kernel
def q83_0 := quick z83.1 z83.2 d83_0 k83_0 2
theorem step83_0_0 : (pairRows.take 40).all q83_0 = true := by decide +kernel
theorem step83_0_1 : ((pairRows.drop 40).take 40).all q83_0 = true := by decide +kernel
theorem step83_0_2 : (((pairRows.drop 40).drop 40).take 40).all q83_0 = true := by decide +kernel
theorem step83_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q83_0 = true := by decide +kernel
theorem double83_0 : fast roots z83.1 z83.2 d83_0 k83_0 2 = true := by
  change pairRows.all q83_0 = true
  apply joinRows 40 step83_0_0
  apply joinRows 40 step83_0_1
  apply joinRows 40 step83_0_2
  exact step83_0_3
theorem checked83_0 : check roots z83.1 z83.2 d83_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table83_0 single83_0 double83_0
def k83_1 : Cache := ![(recBits% 11 0x3692d152ca574aa94d0ea1b43285d09a1141e833c4782f016a2d25a2b414728c514a2543a8650a5b0b49682ae550a494828c5147a0f31e43c05b8b61682a4540a50f81ec3d0790f019c330650bc1702d85a0b21602b85507e0f81e83c06c0d4198320600bc1702d0420800f81e0360680c8130240440800f),(recBits% 11 0x6d25a3b454ae95528a1b42a84d08a0f415e23c2782f01692d15a0a3946a8a512a2143a8650a5acb51692d0560ab9562a8520a394628a3d0790f116e2d85a8a915029c5307a0f21e0340650c81782d85a0b215c2a83e07a0f01a8330640c01782e0440840f81e03a0700d81a03204c0800f),(recBits% 11 0x6d25a3b436829652aa534a28750da1942e85509a1141e83505788f0d69ad25a0a394628a512a2143a852d85a8b49582ac554a494828e518798f11e02e05b8b51682a0530a50f41e43c0670cc1942e85c0b61682b8560aa1001e83c0680cc1903105e0b41102104007c0f01d03806c0d0190260480800f),(recBits% 11 0xda2b4368295529a1942a83505784f0569ad25a2b4146a8c514a214316b2d45a4ab9562aa520a30f31e43c45b8b616a2d0540a614a1ec3d0790f019c328640ba1702d0580ac1541f03d0780d41a0320600b4108200380680c80f)]
theorem table83_1 : correct roots z83.1 d83_1 k83_1 = true := by decide +kernel
theorem single83_1 : fast roots z83.1 z83.2 d83_1 k83_1 1 = true := by decide +kernel
def q83_1 := quick z83.1 z83.2 d83_1 k83_1 2
theorem step83_1_0 : (pairRows.take 40).all q83_1 = true := by decide +kernel
theorem step83_1_1 : ((pairRows.drop 40).take 40).all q83_1 = true := by decide +kernel
theorem step83_1_2 : (((pairRows.drop 40).drop 40).take 40).all q83_1 = true := by decide +kernel
theorem step83_1_3 : (((pairRows.drop 40).drop 40).drop 40).all q83_1 = true := by decide +kernel
theorem double83_1 : fast roots z83.1 z83.2 d83_1 k83_1 2 = true := by
  change pairRows.all q83_1 = true
  apply joinRows 40 step83_1_0
  apply joinRows 40 step83_1_1
  apply joinRows 40 step83_1_2
  exact step83_1_3
theorem checked83_1 : check roots z83.1 z83.2 d83_1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table83_1 single83_1 double83_1
theorem pass83 : certify roots z83.1 z83.2 d83_0 [d83_1] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked83_0,checked83_1,Bool.and_self]
  · decide +kernel
theorem ready83 : ready (base roots) (OddTwo.Small.colour z83.1) z83.2 := word lab tri pass83
def batch : Palette := [z83]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact ready83
end EFL13M33Three.QuadNine.OddFour.Cells.Y5.B83
