module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6.B32
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [131, 304, 328, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z32 : ℕ × Shade := ((recBits% 11 0x1c2584708521a4130a04406808c01212414448350618230050c8911121241851891114224420520a01282484808a0c01502804c0941201b), 1)
def d32_0 : Data := ⟨![[(3, 2), (1, 4), (6, 0), (8, 6), (5, 3)], [(8, 8), (7, 2), (5, 7), (1, 0), (0, 6)], [(0, 8), (2, 3), (7, 5), (8, 2), (3, 6)], [(6, 7), (4, 3), (2, 4), (7, 8), (8, 0)]], ![[[34], [66], [24, 34]], [[34], [160], [160, 257]], [[257], [68, 257]], [[80], [5, 80]]]⟩
def k32_0 : Cache := ![(recBits% 11 0x343a8650aa1341e83505788f0de0bc0646c85902d45a4b45682ac556aa8f19e13c0650c9991320560aa95429c534a494828a32c650c916e2d85a8ac1542a0538a614a1f03d8790d019c330650c81782e85c0b41642c0570ac1001f83e07a0d81a8340620c01782e0440841001e03a0700d019),(recBits% 11 0x68750ca1742283d06788f0de13c0648c8169ad25a0ab155aaa550790f19e13c0650c999232255cab1552a8538a614a29051ca314519832c648b816e2d0558aa1502985287c0f41e43c0680ce198328640bc16c2d0580ae1542003f07c0f41e0360680cc1903005c0b41102003e06c0d019),(recBits% 11 0x343a8650ba15426833c4786f05e0324646c85902d35a2b4155aa9550790f19e13c0650c999232255cab15429c530a594a292520a3946196328648b816c2d0568ac1562a8548a814e2983d87a0f21e0340670c81782e85c0b61682c8570ac0fc1f03c06a0cc1903005e0b8110210400740e01b),(recBits% 11 0x686d0ca1742a84507a0d415e23c2782c8990b205a8b49682ac552aa0f21e33c4784ca1922b055caa94e29a530a5949290518660ca1923205c0b716a2d0570ad1582ac550a915029c530a50f61e83c0680ce1902f05d0b81642c0570aa1001f83d0780d81a8340660c81883005e0b81101f03c0700d019)]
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
def z33 : ℕ × Shade := ((recBits% 11 0x384b08e10a4548660c0a808c0940242480835061813005008890a212420510a114024c4508910c210310520a211c1802b04a0680c016), 1)
def d33_0 : Data := ⟨![[(0, 7), (7, 6), (3, 5), (8, 3), (5, 0)], [(8, 5), (3, 3), (6, 8), (0, 6), (7, 2)], [(2, 0), (4, 3), (8, 8), (6, 5), (5, 4)], [(4, 7), (1, 2), (2, 3), (7, 8), (8, 0)]], ![[[33], [40], [136]], [[9]], [[36], [96], [36, 144]], [[18], [18, 36]]]⟩
def k33_0 : Cache := ![(recBits% 11 0xd0ea1942e85509a0f419e23c3784f0191b22640b5169ad0556aa0f11e13c0650c9992322640ac1572ac554aa14e29a530a594828e518658c916e2d85a8b415a2b0550a814c1f03d8790f01a0338660c81742e05b0b41642c0570ac1001f83d0780d81a8330640c41802e0440840f81e03a0700d81a),(recBits% 11 0xd0ea1b43285d09a0f419e1bc1780c8d91321640b4d692d1556aa9541e43c6780ca193322640ab9552a8538a694b294524a314519832c650c81702dc5a8b415c2b0558aa15229c5307c0f61e83c0680cc1943205e0ba1702d85a0b21582a84007e0f81e03606a0c81782d0440841001f03a06c0d019),(recBits% 11 0x1a1b42e85509a1141a82bc2782f0191b22642c816a2d25a0ab155aaa552788f0194324640ac1562aa538a614b294524a3946196328648c816e2d4568ac1562a8538a614a1ec3d0780d019c3305e0ba1702c8580aa1001f83e07a0d81a8330640c41802f05c0b41102003e0700d81a),(recBits% 11 0xd0da1942a84507a0d415e23c2782f0192322642c816a2d25a2aa954aa83c878cf09e032864cc91912b055caa14e29a530a414728c514660cb1943245c0b51682b8568ac1542a4540a714c2943e07b0f41e4340670ca1742e0590ae1582003f07a0f01b0340640c41802f05a0881081e03a0700d019)]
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
def z34 : ℕ × Shade := ((recBits% 11 0xe1398102a04c0680b01180b0050490920a2041a608c09422825008810a20c410508a01242444808b0c21482504808a110190300540a4140260320600b015), 3)
def d34_0 : Data := ⟨![[(5, 5), (4, 0), (6, 8), (7, 7), (8, 2)], [(2, 0), (4, 8), (8, 4), (5, 2), (7, 5)], [(1, 1), (7, 0), (3, 6), (2, 2), (0, 8)], [(3, 8), (8, 5), (1, 0), (0, 1), (6, 2)]], ![[[80]], [[20], [160]], [[5], [136], [5, 136]], [[65], [10, 65], [34, 65]]]⟩
def k34_0 : Cache := ![(recBits% 11 0x686d0ca1742a83d06a0af11e0bc0648c8990ad45a4b41562aa552aa0f21e33c2650c81582ae554aa14e29a52ca5149290518660cb1943245c0b616a2b8568ab1522a05387b0f41e0340670cc1902f05d0b81642c0570aa1001f83e07a0d81a0330640c41802f05c0b41102104007c0f01d03806c0d019),(recBits% 11 0x68750da1742a84d08a0d415e1bc2782f0190b205a6b49682ab554aa5541e43c4784f0194326648c81582ae558aa94e29a52ca514828e518a28cc194324640b816c2d4570ac1542a4538a60f81e83c0680ce1742e05a0b21602b85507e0f81e83606a0d0198320620c01702d0440841001f03a0700d81a),(recBits% 11 0x343a86d0ba1141e83505788f0de13c0648c8d913205a8b4d682ac556790f19e13c0650c9992322640ac1562aa538a694c296520a394628a330658c91902e05b0b51682b4560ab15029c5287c0f21e0340660ca1902f05d0b816c2c0570ac1542003d0780d81a8330600b81682204007c0d019),(recBits% 11 0x68750da1542683d05786f09e0bc0648c8d91321640b5169ad25a2b41562aa55278cf11e13c064cc9191320558aa95429a52ca514728a330658ca1922e05b8b616a2d0570ad1562a4530a50f61e83c8680ce198328640bc1742d0590ae1582a84007e0f81b0350660c41782e0440840f81e03a06c0d019)]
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
def z35 : ℕ × Shade := ((recBits% 11 0xe11a4548260cc081502603b02602a0d11221440830a11132124208310520828449091114224440860c0148288500961182283204a0900d018), 0)
def d35_0 : Data := ⟨![[(3, 6), (4, 5), (0, 2), (7, 4), (8, 1)], [(6, 1), (8, 4), (1, 2), (7, 5), (3, 8)], [(2, 1), (4, 2), (1, 4), (5, 5), (7, 3)], [(6, 2), (8, 7), (2, 3), (5, 1), (0, 5)]], ![[[17], [24], [24, 33]], [], [[6]], [[65], [36, 65]]]⟩
def k35_0 : Cache := ![(recBits% 11 0x686d0ca1742283505788f09e0b24644c85902d45a4b41562aa552790f19e23c2780ca192320560ab9562aa550a714d29852ca5149290518a28cc1963245c0b716c2d4570ad1582ac550a914c2943d87a0d019c330640bc1742e05a0b21602003e07a0d81a8340660c41802e0440841001e03a0700d019),(recBits% 11 0x68750da1542283d05788f09e0b22642c816a2d25a2b41552a9550790f19e23c2650c99922ae558aa94e29a52ca494828e518658c91902e05b8b616a2d0570ad1562a8548a814e2943d87a0f21a0338660ca1902e85b0b41642c0570ac1541f83e0780d4198320600bc1702d04407c0f01d03806c0d019),(recBits% 11 0x1a1d43685d0aa1342283d06a0af0de13c1780c8990b205a6b49682ab554aa5541e43c4784f0194326640ac1572ac554a694b294524a414728c514660ca1902e05b0b515c2ac550a914c2943e07b0f41a0338660bc1742d0590b015c2a84007e0f41b0350660c81802f05c0b41101f03a0700d81a),(recBits% 11 0xd0ea1b43285508a0f415e23c3784f0592322642c816a2d35a4b45682ac556aa9541e43c4784ca193324644ac1572aa538a694b29051c660ca1922e05a8b415c2b0550a714c2943e07a0f21e0340670c81782e85c0b61682c0570ac1542003f07a0f01b0350680cc1903005c0b41081f03c0700d019)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y6.B32
