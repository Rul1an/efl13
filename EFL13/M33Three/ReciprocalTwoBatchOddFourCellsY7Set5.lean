module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y7.B80
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 196, 296, 336]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z80 : ℕ × Shade := ((recBits% 11 0x701600a83502514a182502a04c08808c451122144082904a063064889010620a2404508610a210310520a2140240460880cc148250480680c00f), 0)
def d80_0 : Data := ⟨![[(8, 8), (2, 3), (7, 1), (0, 2), (6, 7)], [(5, 3), (4, 8), (6, 1), (8, 2), (2, 6)], [(3, 1), (7, 3), (4, 2), (5, 5), (6, 4)], [(1, 3), (7, 8), (4, 6), (5, 2)]], ![[[257], [20, 257]], [[36], [96], [96, 260]], [[24], [72], [24, 384]], [[3], [10], [18], [34], [96], [130], [18, 96], [33, 130], [36, 130], [96, 130]]]⟩
def d80_1 : Data := ⟨![[(5, 3), (6, 4), (4, 2), (2, 6), (7, 8)], [(7, 3), (5, 5), (8, 2), (3, 1), (4, 6)], [(4, 8), (0, 2), (6, 7), (7, 1), (2, 3)], [(8, 8), (5, 2), (1, 3), (6, 1)]], ![[[96], [20, 96]], [[384], [18, 384], [24, 384]], [[20], [20, 129], [20, 257]], [[3], [10], [18], [34], [36], [96], [257], [258], [3, 36], [6, 96], [9, 96], [10, 96], [10, 257], [18, 96], [34, 257], [36, 258], [96, 130], [96, 258]]]⟩
def d80_2 : Data := ⟨![[(7, 3), (0, 2), (5, 5), (6, 1), (4, 6)], [(8, 2), (6, 4), (7, 8), (1, 3), (3, 1)], [(5, 3), (8, 8), (4, 2), (2, 6), (6, 7)], [(4, 8), (7, 1), (2, 3), (5, 2)]], ![[[17], [65], [65, 384]], [[10], [10, 96], [10, 129]], [[20], [96], [20, 96]], [[12], [18], [20], [36], [96], [3, 36], [17, 36], [24, 36]]]⟩
def k80_0 : Cache := ![(recBits% 11 0x7c2783f034628bd16a1b43285d09a0caad54aa851ca3545a8a512a19429e33c4784b596a2d25a0a694c296528a394628a2e05b8b415c2b4560ab15429c530a50f81ec3d0790f019c330640bc1742d85a0b215c2b0550800fc1f0360680cc1903105e0b4110210400780e81b03204c08810),(recBits% 11 0x1f09e0bc0f80a2d4568a50ea1942e85509a0d415562ab554aa55428d518a2d45289510a1d432853c878cb616b2d25a0a714d296528a414628a2dc5a8ae15a2b0558a915029c5307c0f61e83c0670cc1902f05d0b41642c0570aa0fc1f03c06c0d0198320620c01782e0420800f81e03806c0d0190260480880f),(recBits% 11 0xf84f05e028bd16a2b4528750da1942e85509a1141e832ac556aa94728d518a294428750a788f09e02d45a4a694c296528a414728c5145c0b616a2b0558aa15229c530a50f61e4340670ca1902f05d0b61642b0550800fc1f03d06c0d4198310600bc1102003e0780e81c0360680c8130240440800f),(recBits% 11 0xf83f05e028bd16a2b45286d0ca1742283d06a0aaad552a851aa2143a853c4780b596a2d25a0a694c296520a314516c2d45a0ac15629c530a50f61e43c0670ca1902e85b0b01582a83f07c0f01a0330600bc1702104007c0e01b03406409011)]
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
def k80_1 : Cache := ![(recBits% 11 0x3e0fc1781f014628b514a1d4368650ba1542684507a0d41555aaa552aa14628b514a2143a853c6788b616b2d45a0a714d298528a494728a2e05b0b515c2b4560a915029c5307c0f61e0340650c81782e85b0b41642c0560aa0f81e83c06c0d4198320620c01782e0440800f81e03a06c0d0190240440800f),(recBits% 11 0x3e13c1d18a2f4568a50ea1b42e85509a0d415562aa552a354628b512a2143a863c878cf11e02d85a8b414e29a530a594a29051ca31451702d85a0ae15a2b0550a915029c5287a0f21e0338660ca1902e05b0b41602b8550800f81e83c06c0cc1903105e0b8110210400780e81c0360680c8130240440800f),(recBits% 11 0x7c2782f03e028bd16a2b4528750da1742a84d07a0aab154aa851ca3145a8a512a1d429e43c6784b616b2d25a0a714d296528a494828a2d85a8b415c2b4560ab1542a4540a50f81ec3d0790ce1942f05c0b61642c05707e0f81e83606a0d01903005e0b41082003e0780e01b03204c09011),(recBits% 11 0x1f07e0bc0d17a2d45686d0ba0f41955aaa552aa146a8b514a2143a8650a788b51692d052ca514728c5145b0b415a2a8540a714a1ec3d0790f019c330650c816c2d0580ae1582a83f07c0f41a8320600b81682103e0780e01b03406409010)]
theorem table80_1 : correct roots z80.1 d80_1 k80_1 = true := by decide +kernel
theorem single80_1 : fast roots z80.1 z80.2 d80_1 k80_1 1 = true := by decide +kernel
def q80_1 := quick z80.1 z80.2 d80_1 k80_1 2
theorem step80_1_0 : (pairRows.take 40).all q80_1 = true := by decide +kernel
theorem step80_1_1 : ((pairRows.drop 40).take 40).all q80_1 = true := by decide +kernel
theorem step80_1_2 : (((pairRows.drop 40).drop 40).take 40).all q80_1 = true := by decide +kernel
theorem step80_1_3 : (((pairRows.drop 40).drop 40).drop 40).all q80_1 = true := by decide +kernel
theorem double80_1 : fast roots z80.1 z80.2 d80_1 k80_1 2 = true := by
  change pairRows.all q80_1 = true
  apply joinRows 40 step80_1_0
  apply joinRows 40 step80_1_1
  apply joinRows 40 step80_1_2
  exact step80_1_3
theorem checked80_1 : check roots z80.1 z80.2 d80_1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table80_1 single80_1 double80_1
def k80_2 : Cache := ![(recBits% 11 0xf84f07e068c517a2d4568a50ea1b43285d0aa1341e82aac556aa954a8d518a2d44a8850e790f09e02d85a4b414e29852ca514728a2e05a8b415c2b4558aa1522a05287b0f41e43c0670cc1943205c0b61682c0550800fc1f03d0780d81a8340640c41802f0440840f81e03a0700d8190260480880f),(recBits% 11 0x7c2783f034628bd16a1d43285d08a0f41955aa9550a3945a8a512a21429e43c6780b596a2d0538a614a292520a394516e2d85a8b415c2b0550a915029c530a50f61e83c0680ce198328640b816c2d0590b015c2b05507e0f41e0340660bc1702d0440800f81e03a0700d81a03204c0800f),(recBits% 11 0x3e13c1f82f014628b514a1b43285509a1141e82aab554aa55428e518a2d45289510a1d432853c6788b596a2d25a0a694c296528a394628a2e05b0b515c2b4560ab15029c5307c0f61e43c0650c81782e85b0b41642c0560aa1001f03c06c0d4198320620c01782e0440800f81e03a06c0d0190260480880f),(recBits% 11 0x7c1f82f0145e8ad14a1b43285d0aa1141e82aab554aa146a8c514a2143a853c4784b596a2d25a0a694c296528a414728c5145a0ac1562a8538a614a1ec3d0790ce1942e85c0b015c2b03f07a0d0198320600b81682103e0780e01a03204808810)]
theorem table80_2 : correct roots z80.1 d80_2 k80_2 = true := by decide +kernel
theorem single80_2 : fast roots z80.1 z80.2 d80_2 k80_2 1 = true := by decide +kernel
def q80_2 := quick z80.1 z80.2 d80_2 k80_2 2
theorem step80_2_0 : (pairRows.take 40).all q80_2 = true := by decide +kernel
theorem step80_2_1 : ((pairRows.drop 40).take 40).all q80_2 = true := by decide +kernel
theorem step80_2_2 : (((pairRows.drop 40).drop 40).take 40).all q80_2 = true := by decide +kernel
theorem step80_2_3 : (((pairRows.drop 40).drop 40).drop 40).all q80_2 = true := by decide +kernel
theorem double80_2 : fast roots z80.1 z80.2 d80_2 k80_2 2 = true := by
  change pairRows.all q80_2 = true
  apply joinRows 40 step80_2_0
  apply joinRows 40 step80_2_1
  apply joinRows 40 step80_2_2
  exact step80_2_3
theorem checked80_2 : check roots z80.1 z80.2 d80_2 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table80_2 single80_2 double80_2
theorem pass80 : certify roots z80.1 z80.2 d80_0 [d80_1, d80_2] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked80_0,checked80_1,checked80_2,Bool.and_self]
  · decide +kernel
theorem ready80 : ready (base roots) (OddTwo.Small.colour z80.1) z80.2 := word lab tri pass80
def batch : Palette := [z80]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact ready80
end EFL13M33Three.QuadNine.OddFour.Cells.Y7.B80
