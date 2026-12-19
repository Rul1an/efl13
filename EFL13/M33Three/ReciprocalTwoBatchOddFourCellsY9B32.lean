module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B32
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [224, 292, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z32 : ℕ × Shade := ((recBits% 11 0x1c83486904929230220338344484104a082845048890a2124208310418022843085108188308600a4128240470640c0150290480540a00d), 1)
def d32_0 : Data := ⟨![[(4, 3), (5, 5), (8, 0), (7, 7), (3, 8)], [(3, 2), (1, 8), (5, 3), (8, 7), (7, 5)], [(2, 8), (6, 0), (5, 2), (0, 6), (8, 5)], [(6, 4), (7, 6), (4, 0), (2, 7), (8, 8)]], ![[[24], [40], [40, 130]], [[130], [24, 130]], [[65], [68], [68, 257]], [[20], [80]]]⟩
def k32_0 : Cache := ![(recBits% 11 0x68750da1742a84d08a0d415552a9550a614b295528a394628b512a1942994326648c89582ae558aa95429c530a594a292520a39451e83cc790cb1902b8568ac1542a4538a50f41e4340670cc1942f05d0b81602b85607e0f81e0350680cc1903005e0b81682204207c0f01d03806c0d0130240440800f),(recBits% 11 0xd0ea1942a84d07a0d41555aaa552a5d4b295528a354528850ea1942994326648c89902b055cab15529c530a514828e518a28f41e63c4780cc196324570ad1542a4530a50f81e83c8680ce198328640ba1702d0590b015c2a83f07c0f41b0350680c41802f05c0881082003c0740e01a03204c09011),(recBits% 11 0xd0da1942e85507a0d415562ab554aa55429852ea594aa8e51aa3145a8a512a1d42994324640ac15729c534a614a28e5147a0f31e23c0660cb1902b8568ab1542a4530a50f81ec3d0790f01a0338660ca1742e05b0b41642b85607e0f81e8360680cc1903105e0b8168220420800e81b03404c0800f),(recBits% 11 0xd0da1942e85508a0f419562ab554a614b29451ca354628a512a2142994326560ab15529c530a594929051ca30f41e63c4780cc196324640ae15a2b0558a914e2985287c0f21e0340650bc1742d85a0b01582a84007c0f41e03606a0d0190310600bc1702d04407c0f01d0360680c8130240440800f)]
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
def z33 : ℕ × Shade := ((recBits% 11 0xe4192502e02c04704e0510a2042682904a08408504a0111210418610c0146218428840c418430050094118228320600a8148250320600700c), 3)
def d33_0 : Data := ⟨![[(5, 1), (4, 0), (2, 6), (6, 8), (8, 7)], [(4, 8), (8, 1), (5, 2), (7, 5), (3, 4)], [(3, 1), (6, 7), (8, 5), (1, 2), (7, 0)], [(2, 7), (6, 5), (7, 4), (8, 6), (0, 8)]], ![[[20], [20, 258]], [[40], [48], [40, 129]], [[66], [130], [12, 130]], [[65], [132]]]⟩
def k33_0 : Cache := ![(recBits% 11 0xd0ca1742a84507a0d415562ab554aa55429852aa5146a8c516a2944a8850ea18ca192320560aa95429c530a594928e518a28f41e63c8660ca1922b8568ac15029c5307b0f41e0340670bc1742e05a0b21602a84007e0f41e03606a0cc190310600bc1702d0440840f81e03a0700c8130240440800f),(recBits% 11 0xd0ea1b43284d08a0f415552a9550a614b29551ca3145a8a512a1d42994326648c89582ae554aa14e29a530a514828e518a28f41e232c648ae15a2ac550a91502985287b0f41e4340670cc1742e05b0b21602b85607c0f41e0350680cc1903005c0b41102104007c0f01d03806c0d0190260440800f),(recBits% 11 0x343a85d0aa1342283505556aa954a9752ca554a28c514a2143a8632864cc91902b0558aa14e298524a414728a3d0798f11e0330658ca1922b0558aa1522a0538a50f81ec3d0680ce1983285e0b816c2d0590b015c2b0550800fc1e8360680cc1882f05c0881001f03c0700d81a03204c0800f),(recBits% 11 0x343285d0aa0f41a82aac556aa55429752aa3946a8b510a1942994326648c81582ae558a714d298528a41451e83cc790f0196328648c815c2b4560ab1542a0538a60f81ec3d0790d019c330650bc1742d85a0ae1582a84007e0f81b0340660c81802f05c0b41102104007c0e01b0340480880f)]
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
def z34 : ℕ × Shade := ((recBits% 11 0xe43a4548649490813019c138170088908206408508a01112103045008a10a21029049090110188300560940d01902e0380680c), 1)
def d34_0 : Data := ⟨![[(7, 6), (1, 5), (2, 7), (6, 3), (5, 8)], [(4, 7), (8, 0), (6, 4), (3, 5), (5, 6)], [(3, 7), (8, 3), (5, 0), (0, 6), (7, 2)], [(6, 8), (7, 3), (8, 7), (2, 0), (4, 6)]], ![[[6], [6, 33]], [[24], [80], [24, 34]], [[9], [33], [33, 136]], []]⟩
def k34_0 : Cache := ![(recBits% 11 0xd0ea1b43285509a1141e83505558aad552a9530a5d4aa8e51aa3144a8850e650c91902b0554aa14e298528a494728c514798f21e23c0658ca192320568ac15429c530a50f81ec3d0790f01a0338650c81782e05a0b21602b8560aa1001e83c06a0d0190310600bc1702d0440840e01a03204c0900f),(recBits% 11 0x343a86d0ca1542684505558aa55429852ea594aa9451ca354628a512a1d43285328644ac1572aa550a714d296528a494828a3cc790f1194324640ad1562a8540a714c2943e07a0d019c3285e0ba1702d8590b015c2b04007c0f41e0360680cc1903105e0b81682104007c0f01d03806c0d01902604808810),(recBits% 11 0x1a1b43285509a0f41555aaa552a5d4b295528a3545a8a50ea1942994326648c89902ae558aa95429c534a614b294524a31451e63c4780cc196324570ad1562a8548a50f81ec3c8680ce198328640bc1742e05a0b215c2b0550800fc1f03606a0d01982f05c0881001f03c0740d81a03204c08810),(recBits% 11 0x1a1d43685d0aa1342283505558aad552a8530a594a28e518a2944a8850ea14c9992322560ab15529c534a614b29251ca30f31e43c4780cc196328648c815c2b4560ab1542a4540a714a1e83c8780cc1943205d0b81682c0570ac1542003e0780d81a8340660c41802f05c0b41001f03c0740d81a0260480800f)]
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
def z35 : ℕ × Shade := ((recBits% 11 0x721641c8148a4840981101a0238344488109211414810a090a212418829041422284408610a188308520a0120228440620c01581a0320600b00d), 5)
def d35_0 : Data := ⟨![[(5, 4), (8, 8), (6, 3), (3, 7), (7, 0)], [(8, 6), (7, 2), (2, 8), (5, 3), (6, 1)], [(0, 8), (8, 0), (2, 2), (3, 1), (4, 4)], [(1, 0), (4, 8), (8, 2), (7, 3), (5, 7)]], ![[], [[132]], [[5], [9], [9, 80]], [[48], [258], [48, 258]]]⟩
def k35_0 : Cache := ![(recBits% 11 0xd0ea1b42a84d08a0f415552a9550a5d4b295528a354628b510a1d4328532864cc89902ae554aa14e29a52ca514928c514798f21e2330650c915c2b4560ab1522a0538a60f81e83c8780d019c330650c81782e85c0b61682c8580ac1542003d0780d81a03205e0b81682204007c0f01d03806c0d0130240440800f),(recBits% 11 0x343a8650ba1342283d06558aad552a8530a5d4728d518a294428750a64cc91902ae554aa14d29852ca414728c5147a0f21e23c0660ca1902b8560ab1542a4538a60f81ec3d0790d019c328640ba1702d85a0b215c2b0550800f41e03606a0cc190310600bc1702d0440840f81e03a0700d0190260480880f),(recBits% 11 0xd0ea1b43285509a1141d562aa552aa14c29752aa5146a8c516a2944a8750c64cc89902b055caa14e29a530a594a292520a39461e63c8780cc192320570ad1582ac550a915029c5307a0f21e0338650c81702d85a0b015c2b04007a0f01b0340660c41782204207c0f01c03404c09010),(recBits% 11 0x1a1d42e84d08a0d415562aa552aa14c29652aa514728c516a2543a8650a650c99902b055cab15529c534a614b29051ca31451e63c8658c91902b4560ab15029c530a50f81ec3d0780d019c330640bc1742e0590ae1542003e07a0f01b0350680c41802f05c0841001f03a0700d81a03204c09010)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B32
