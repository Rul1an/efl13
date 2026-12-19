module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y0.B16
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [7, 200, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z16 : ℕ × Shade := ((recBits% 11 0x740542a8108e08c0a81302202c044848450820a410814c111321442483105208304600a21422804909111221c3084b0880c8180290500981281e), 3)
def d16_0 : Data := ⟨![[(5, 0), (8, 4), (3, 1), (4, 7), (0, 5)], [(1, 1), (7, 6), (2, 7), (0, 0), (3, 4)], [(6, 2), (2, 1), (7, 8), (5, 5), (4, 6)], [(7, 7), (6, 1), (1, 0), (8, 6)]], ![[[17], [40], [17, 96]], [[9], [9, 258]], [[36], [68], [36, 129]], [[65], [66], [130], [258], [17, 258], [40, 66], [66, 129], [66, 144], [68, 258], [96, 258]]]⟩
def d16_1 : Data := ⟨![[(8, 0), (5, 5), (3, 4), (7, 6), (1, 1)], [(8, 6), (6, 1), (5, 0), (7, 8), (4, 7)], [(1, 0), (2, 7), (6, 2), (3, 1), (8, 4)], [(2, 1), (7, 7), (0, 5), (4, 6)]], ![[[130], [130, 264]], [], [[258], [260], [24, 258]], [[9], [12], [17], [20], [36], [65], [129], [130], [144], [12, 144], [17, 40], [17, 130], [17, 258], [20, 65], [20, 129], [20, 130], [36, 65], [36, 129], [36, 130]]]⟩
def d16_2 : Data := ⟨![[(5, 0), (0, 5), (2, 7), (8, 4), (4, 6)], [(7, 8), (8, 6), (6, 1), (1, 0), (5, 5)], [(3, 1), (6, 2), (7, 6), (8, 0), (4, 7)], [(7, 7), (1, 1), (0, 0), (3, 4)]], ![[[20], [36]], [[66], [130], [33, 66]], [[24]], [[9], [17], [40], [65], [129], [130], [144], [258], [9, 130], [9, 258], [17, 40]]]⟩
def k16_0 : Cache := ![(recBits% 11 0x34b295d28a3145e8b514a1d43285508a0f4156a2d25a0a614ba9652aa5146a8c516a294428750ca14f21e33c4560ab9562aa550a714d29852ca514728c5147a0f21e2330648b816e2d85a8ae15a2b0558a814e2983e0790f01a0330650bc1702d85a0ac1541f83d0780d81a8330640c01702d),(recBits% 11 0x695d2aa534a28c517a2b4528750da1742683d06a0ab4d692d0530a5d4a28e51aa3144a8750a78cf11e13c0560ab9552a8538a694c292518a28f41e63c8788f0196324640b816e2d0570ad1582ac548a714c2943d87a0f21e0340650c81782e85c0b61642b85607e0f41e0350680cc1782d),(recBits% 11 0x1a594ae94d28a3145e8b50ea1b43285d0aa1342283d06a0ab4d68ad0530a5d4a28e516a2944a8850c790f11e12b055ca694c296524a414728c3c8788f0198328648c816c2d0570ac1562a4530a50f61e83c8670cc1902e85b0b41602b8550800f81e03606a0d0198320600bc1702d),(recBits% 11 0x695529a5145a8ad14a1741e835055a6b4968a9752ca5546a8b510a1d431e33c4780ab9562a8528a41471e63c8788f0196328648b616a2d0568ab1542a0538a614a1ec3d0790f019c328640ba16c2d0580ae1541f83e07a0f01a8330640bc1702d)]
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
def k16_1 : Cache := ![(recBits% 11 0xd2ca574a68c517a2d45686d0ca1742684507a0cb5168ad0530a594aa94518a2944a8750ca14f21e33c0560ab9562aa550a614b294524a414728c5147a0f31e43c0660cb1902e05b0b415a2b0550a915029c5287c0f61e43c0680ce1983285d0b816c2d0580ae1582a84007e0f01a8330640c41702d),(recBits% 11 0x1a594aa94d18a2f45a8ad0da1942e84d08a0f419692d15a0a614b295528a394628b514a2543a8650a790f19e02b0558aa14e29a530a414728a3cc788f0196324640b816e2d4570ad1562a8548a614a1ec3d0790f019c328640b816c2d0580ae1542003f07c0f41e03606a0d0198320620c01782e),(recBits% 11 0x34aa94d28a2f45286d0ca1141e835055a6b4968ad0530a5d4b29451ca354628b512a21432853c6784f01582ae550a714d296524a41451e83cc790f11e0330650c81702dc5b0b415c2b4558a915029c530a50f81e43c0680ce1982f05d0b816c2c8570ac1542003e0780d81a0330620bc1702d),(recBits% 11 0xd2ba554a694517a2d45686d0ca15422835055a4b414ba9651aa29442853c6788f09e02ae558aa94c296528a41451e43c4780cb1943205b0b515a2b0558aa1502985287a0f21e0330650b816c2d05607e0f41a8340660c81702d)]
theorem table16_1 : correct roots z16.1 d16_1 k16_1 = true := by decide +kernel
theorem single16_1 : fast roots z16.1 z16.2 d16_1 k16_1 1 = true := by decide +kernel
def q16_1 := quick z16.1 z16.2 d16_1 k16_1 2
theorem step16_1_0 : (pairRows.take 40).all q16_1 = true := by decide +kernel
theorem step16_1_1 : ((pairRows.drop 40).take 40).all q16_1 = true := by decide +kernel
theorem step16_1_2 : (((pairRows.drop 40).drop 40).take 40).all q16_1 = true := by decide +kernel
theorem step16_1_3 : (((pairRows.drop 40).drop 40).drop 40).all q16_1 = true := by decide +kernel
theorem double16_1 : fast roots z16.1 z16.2 d16_1 k16_1 2 = true := by
  change pairRows.all q16_1 = true
  apply joinRows 40 step16_1_0
  apply joinRows 40 step16_1_1
  apply joinRows 40 step16_1_2
  exact step16_1_3
theorem checked16_1 : check roots z16.1 z16.2 d16_1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table16_1 single16_1 double16_1
def k16_2 : Cache := ![(recBits% 11 0xd2ca554a694518a2b4528750ba1542683d055a4b456829852ea554a28e51aa3145289510a1d429e43c4784ac1572aa550a694c296528a494828a3cc790f119832c648b716a2b8568ac1562a4540a70f61e83c8780ce1942e85c0b61682c0570aa1001f83c06c0d41a0330640c01782d),(recBits% 11 0xd2ca574aa8c517a2d4528750ca1542684507a0ab5169ad25a2a614ba9652aa3145a89510a1d431e33c2780ac1572aa538a5149290518a28f31e43c4780cb194324640b716c2d0560ab1542a0538a60f81ec3d0790f01a0330650c81782e05b0b21602b05507e0f81e83c06c0d0198320620c01782d),(recBits% 11 0x1a594aa94d18a2d4528650ba1542683d06a0ab4d68ad0530a5d4aa9451ca3545a8a512a21429e43c6788f01582ae558aa14e29a528a414728a3cc790f11e032c650c91702dc5a8b415c2b4560aa1522a0538a614a1ec3d0660ca1902e85c0b61682c0570ac1001f83e07a0d81a8340660c41802e),(recBits% 11 0x34aa94d28a2f45a8ad14a1b43284506a0ab4968a9752ca5546a8c510a18f11e13c055cab1552a8534a614a290518798f21e23c0650c916e2d85a8b415a2b0550a814c2943d0790f019c328640ba1702d0580aa0f81e83c0680c81702d)]
theorem table16_2 : correct roots z16.1 d16_2 k16_2 = true := by decide +kernel
theorem single16_2 : fast roots z16.1 z16.2 d16_2 k16_2 1 = true := by decide +kernel
def q16_2 := quick z16.1 z16.2 d16_2 k16_2 2
theorem step16_2_0 : (pairRows.take 40).all q16_2 = true := by decide +kernel
theorem step16_2_1 : ((pairRows.drop 40).take 40).all q16_2 = true := by decide +kernel
theorem step16_2_2 : (((pairRows.drop 40).drop 40).take 40).all q16_2 = true := by decide +kernel
theorem step16_2_3 : (((pairRows.drop 40).drop 40).drop 40).all q16_2 = true := by decide +kernel
theorem double16_2 : fast roots z16.1 z16.2 d16_2 k16_2 2 = true := by
  change pairRows.all q16_2 = true
  apply joinRows 40 step16_2_0
  apply joinRows 40 step16_2_1
  apply joinRows 40 step16_2_2
  exact step16_2_3
theorem checked16_2 : check roots z16.1 z16.2 d16_2 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table16_2 single16_2 double16_2
theorem pass16 : certify roots z16.1 z16.2 d16_0 [d16_1, d16_2] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked16_0,checked16_1,checked16_2,Bool.and_self]
  · decide +kernel
theorem ready16 : ready (base roots) (OddTwo.Small.colour z16.1) z16.2 := word lab tri pass16
def batch : Palette := [z16]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact ready16
end EFL13M33Three.QuadNine.OddFour.Cells.Y0.B16
