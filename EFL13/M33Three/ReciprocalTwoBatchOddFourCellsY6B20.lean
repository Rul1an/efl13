module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0x70961098302e03405604c058024248288906a0c300504a01122224288410714428450093114224430630a4128248480880c0148260480580a814), 6)
def d20_0 : Data := ⟨![[(8, 4), (5, 3), (2, 2), (4, 5), (7, 1)], [(1, 4), (0, 0), (8, 1), (3, 3), (6, 2)], [(7, 8), (1, 1), (4, 0), (0, 2), (8, 3)], [(2, 3), (7, 2), (6, 4), (8, 7), (5, 5)]], ![[[20], [20, 96], [20, 160]], [[10], [10, 17]], [[17], [258], [17, 258]], [[192], [36, 192]]]⟩
def k20_0 : Cache := ![(recBits% 11 0x68750da1942e84d08a0f419e1bc2782f0191b22640b4968ad0556aa9549e33c4780ca192320560ab9552a8538a614b294524a414728c514660cb1943205c0b71682b8568ac1542a4540a70f81e83c8780d01942f05c0b61682b8560aa0fc1e83c06c0d4198320620bc1702d0440840f81e03a0700d019),(recBits% 11 0x1a1d43685d09a11415e1bc2782f0192323644c816a2d35a4b45682ac554aa4f19e13c0648c89902ae558aa95429a530a594828e514660ca1923205c0b716c2d45a0ae15a2b0558a915029c3e07a0f21e0340670cc1942f05d0b816c2c8580aa1001e83c0680cc1882f05a0881082003a0700d819),(recBits% 11 0xd0da1941e83505788f0de13c1648c8d90ad45a6b45562ab554aa4f21e33c4780c9991320560ab9562aa550a714d298528a494728c330658ca1923205c0b716c2d4570ad1582a8548a714c2943e07b0f21a0338650c81782e85a0b21542003f07c0f01b0340640c41782e05a0881081e03a06c0d019),(recBits% 11 0xd0ea1942e85509a0f41a82bc4780c8d913205a8b4d692d0558aad541e33c2780ca193322560ab95529a52ca5149290518a28ca1923205b8b616a2b4560ab1542a0530a50f81ec3d0790f01a0338650bc1702d85a0b21602b8560aa1001f83e07a0d81a8340640c01782e05a0881082003e0740d81a)]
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
def z21 : ℕ × Shade := ((recBits% 11 0x1c2148e0540981101a02b02602c01412804849051120d418600a0912214424831041422804988910c188308600a4140250440640c41502804a0580a814), 4)
def d21_0 : Data := ⟨![[(3, 1), (6, 3), (4, 8), (0, 0), (2, 2)], [(8, 5), (7, 8), (3, 0), (1, 1), (4, 3)], [(8, 3), (7, 2), (5, 6), (6, 0), (1, 8)], [(0, 8), (8, 2), (2, 3), (5, 7), (7, 0)]], ![[[9], [17], [80]], [[10], [10, 144]], [[34], [66]], [[5], [36]]]⟩
def k21_0 : Cache := ![(recBits% 11 0x68750da1942e85509a0f41a82bc4786f09e0324646c8990b205a8b4d68ad0558aad552a93c878cf119332055cab15429c534a614a29251ca28cc1963285b8b51682b4560ab1542a4538a614a1f03d8790ce1943205e0ba16c2d0590ac0fc1f03d06c0d41a03305e0b81001f03c06c0d019),(recBits% 11 0x343a8650ba1342283d06788f0de13c0648c8d912d35a4b41562ab550790f11e13c064cc9191320560ab9562aa550a714c296528a494828e518658c91902e05b8b61682b8560ab1542a4540a714c2943d8790f019c330650b816c2d0570ac1542003f07a0f01b0330620c01702d04407c0f01d03806c0d019),(recBits% 11 0x686d0ca1742684506788f09e0324646c816a2d35a0ab155aaa550790f09e0328648c81582ac554aa14b294524a394628a330658c916e2d45a0ad1542a4540a614a1f03d87a0f21e0340670cc1943205d0b816c2d0590b015c2b0550800fc1e83c06a0d0198320620c01782d04007c0f01d03806c0d019),(recBits% 11 0x68750ca1542684507784f05e0322642c8169ad25a2b4155aaa552aa0f21e23c2780ca193324640ac1572aa550a714d29852ca514929051ca30cc1923205c0b515c2b0550a914e2983e07a0f21e0340670ca1902f05d0b816c2d0590b015c2b04007e0f41e03606a0d0198320620c01782103e0780e81a)]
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
def z22 : ℕ × Shade := ((recBits% 11 0x38470852098501a02b02602a0940a8048083906181300508a0111216418518901121843004a092118228440640c4150290500940d017), 0)
def d22_0 : Data := ⟨![[(0, 1), (1, 3), (7, 8), (8, 5), (6, 7)], [(7, 2), (3, 5), (8, 7), (1, 1), (4, 8)], [(2, 7), (3, 4), (5, 5), (8, 2), (0, 3)], [(4, 2), (7, 4), (2, 5), (8, 8), (5, 6)]], ![[[66], [66, 257]], [[10], [144], [10, 144]], [[9], [9, 36], [9, 160]], []]⟩
def k22_0 : Cache := ![(recBits% 11 0xd0ea1942a84d07a0cf0de0bc0646c85902d45a6b45562ab552aa0f19e23c0648c89902ae558aa95429a528a414728c330658c91902e05b8b616a2b8568ac1542a4540a714c1f03d87a0f01a0338660ca1902f05d0b81682c0570ac1001f83e07a0f01a8340640c41802f05c0881082003c0740e01a),(recBits% 11 0x1a1d42e85509a1141a82bc4786f09e0b24646c85692d1558aad551e43c6788f09e0326648c81582ae558aa94c296528a494828e518a28cb1943205c0b616a2d0570ac1562a4540a714c2943d87a0f019c330650c81702d85a0b01582a84007e0f81e0360640c41802f0440800f81e03806c0d019),(recBits% 11 0x343a8650ba1541e83505788f0de13c1780c9191b215a8b4d692d15a0ab155aaa55078cf09e032864cc89902b0558aa94e29a530a594a29051ca28cc1963205c0b716a2b8558aa1502985287b0f41e0340670cc1942f05d0b816c2d0580ae1582003f07c0d81a83405e0b4110210400700d81a),(recBits% 11 0x343a8650ba1541e83505786f09e0323644c816a2d35a4ab155aaa55078cf11e13c0650c99912b055caa94e29852ca514929051ca28ca1923205b8b51682b4560ab15029c530a50f81ec3d0790d019c3285d0b816c2c8580ae1581f83d0780d81a8340660c81883005e0b81102103c0740d019)]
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
def z23 : ℕ × Shade := ((recBits% 11 0xe12c2148a60cc08130118130150090510a2041e604a11412804448810a21028c4508910c214420620c2140230310500981201a0320600b015), 1)
def d23_0 : Data := ⟨![[(1, 4), (0, 3), (8, 8), (5, 5), (7, 0)], [(7, 7), (2, 8), (5, 4), (8, 6), (1, 3)], [(8, 0), (7, 4), (0, 2), (4, 8), (3, 7)], [(3, 0), (6, 8), (4, 5), (8, 7), (2, 4)]], ![[], [[6], [34]], [[17], [144]], [[80], [12, 80], [36, 80]]]⟩
def k23_0 : Cache := ![(recBits% 11 0x343a86d0ba1342282bc3784f05e0322642c8169ad25a2b4155aaa550790f11e13c0650c9992322640ac1572ac550a714c296520a3945198324640b616a2d0570ac1562a4538a50f81ec3d0790f01a0338660ca1902e85c0b61642c0570800fc1f03d0780d81a8340660c41782d0440841001f03a0700d819),(recBits% 11 0xd0ca1742a84d07a0d415e23c2782c9191b215a8b4d692d1556aa9549e43c6784f0194326648c89572ac550a694c296528a494828e518a28cc1963205c0b71682ac550a91502983e07a0f21e0340670cc1902e85c0b61682c8580ac1542003f07c0f01a8340660c81883005e0b8168210400740d819),(recBits% 11 0x1a1d43685d09a11419e23c3784f0192323644c816a2d0556aa9541e43c6784f0192322640ac1572ac554aa14e29a530a594a292520a30ca1923205c0b716c2d4570ad1582ac550a814c2943d0790f01a0330650c81782e05b0b21541f83d0780d41a0330640c01702d0420800f81e03a0700d019),(recBits% 11 0x1a1d43285d0aa1341e83505788f0de13c0648c8d91321640b5169ad15a0ab155aaa552790f19e23c0650c81572ac550a714d294524a414719832c650b716c2d4570ad1582ac550a914e2985287c0f61e4338650c81782e85b0b01582a83f07c0f41b0350680cc1883005c0800f81e03806c0d019)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y6.B20
