module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B20
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [76, 131, 352, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z20 : ℕ × Shade := ((recBits% 11 0x39072058084304a0840a81301980a825028891021041c835061422804c49810b20c414610a21422804988a1101883084908809c0d015), 2)
def d20_0 : Data := ⟨![[(0, 3), (6, 7), (2, 6), (4, 8), (7, 4)], [(8, 8), (7, 0), (3, 4), (4, 7), (1, 1)], [(2, 7), (3, 1), (6, 4), (1, 3), (8, 0)], [(0, 5), (8, 7), (5, 3), (6, 0), (7, 8)]], ![[[65], [48, 65]], [[10]], [[6], [10]], [[33]]]⟩
def k20_0 : Cache := ![(recBits% 11 0x34b295d2aa534a28c517a2b4528750da1742a84507a0cf0de13c0646c85902ab554aa55429752aa50ca192320538a614a292520790f11e0330658ca1902e05a8b415c2b4560ab1542a4540a714c1f03c8780d01943205e0b816c2d0590ae1581b0350680cc1903105e0b81081f03c0740e01a),(recBits% 11 0x69652ba534628bd16a2b4368650ba13422833c4786f09e0324646c89902ac556aa14ba96528650c9191320534a614b292520a394628a3d0788f0198324640b816e2d85a8ad1582ac550a915029c5287c0f21e0340660c81702d85a0ae1582a8350640c41802e04207c0f01d03806c0d019),(recBits% 11 0xd2ba554a28bd16a2b43285d0aa1141a82bc4786f05e0324646c8990b20558aad552a8530a5d4b194326644c814e296528a494828c5147a0f31e23c0660cb1942e05b8b616a2b8560ab1542a0538a614a1f03d87a0f019c330650bc1702d85a0b21602b8550680c81883005e0b41101f03a0700d81a),(recBits% 11 0xd2ca574aa94518a2f45a8750da1942a84d08a0ef09e0bc0646c85902ab554aa54ba9652aa50ca192322530a594a29251ca30f41e63c4780cc1963205b8b51682b8568ab1522983e07b0f41e43c0680cc1943205e0ba1702d85a0b21602b85606c0d0198320600bc170220420800f81e03a0700d81a)]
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
def z21 : ℕ × Shade := ((recBits% 11 0x721640b036021141181101d8128044284908a0e41a830a190920830451892114220430850c4184300500940a81482504806c0b014), 1)
def d21_0 : Data := ⟨![[(5, 7), (0, 4), (7, 0), (1, 3), (8, 6)], [(6, 7), (2, 3), (1, 0), (0, 2), (7, 8)], [(6, 5), (7, 3), (2, 7), (4, 6), (8, 0)], [(3, 5), (6, 6), (5, 0), (8, 7), (4, 3)]], ![[[33]], [[6], [66], [66, 132]], [[132]], [[24], [24, 33]]]⟩
def k21_0 : Cache := ![(recBits% 11 0x1a574aa94517a2d4568a50ca1742a84507a0af11e1bc0648c8d90aac556aa55429752aa50ca193324644c814e29852ca514929051ca28f41e63c8788cc196328648b816e2d8570ac1562a05387c0f61e83c8680ce198328640bc1702d0590b01541a0330640c41782d0440800f81e03a0700d819),(recBits% 11 0x34b295d2aa534a28c516a2943a86d0ba1541e83505786f09e0b23644c85902aa552aa14ba9652864cc919129c52ca494728c3d0790f11e032c650c91902e05b8b61682b8568ab1542a4538a614a1f03d87a0f21a0338660c81782e85b0b41642b05506c0d4198320620bc1682103c0740d819),(recBits% 11 0x1a574aa94d28a2f4568a50da1942e85508a0f41a82bc4786f0992323644c81562ab554aa14c294328648c894e29a530a594929051ca30f41e43c4780cc196328648c81702dc5a8b415c2b4560ab15229c530a50f81e43c0680ca1902f05c0b61682b8560aa0d81a0330640c41802f05a0881081f03c0740e01a),(recBits% 11 0x69652aa534628b515a2943a8650ba1542683d06a0af11e1bc2780c9191b21640ab155aaa552a614ba9652864cc919029c534a614a292520a39451e63c4780cc1963245c0b716a2d0570ad1562a4540a50f41e4338660ca1902e85c0b61682c0560aa0d81a8340600bc170220420800f81e03a0700d81a)]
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
def z22 : ℕ × Shade := ((recBits% 11 0x1c8360ac0c2284104a04c08604a0d112214408450820e418504a010820e308608c01402484808510818c2804a092118150250360580a814), 3)
def d22_0 : Data := ⟨![[(5, 2), (0, 1), (7, 6), (1, 7), (6, 5)], [(6, 2), (2, 6), (5, 4), (4, 0), (8, 1)], [(7, 1), (8, 7), (4, 5), (2, 2), (0, 6)], [(8, 8), (1, 2), (6, 7), (3, 6), (7, 0)]], ![[[66], [66, 160]], [[20], [260], [20, 192]], [[5], [20], [20, 257]], [[136], [6, 136]]]⟩
def k22_0 : Cache := ![(recBits% 11 0x1a574aa94d28a3145e8b515a2943a8650ba1542684507a0af0de0bc0648c8d90aac552aa14c29752aa50c9992322640a614a29051ca28f41e43c4660cb1942dc5b0b515c2b0558a915029c3e07b0f41e43c0680ce1983205e0b61682c8580ae1541b0340660c81883005e0881001f03c0740d819),(recBits% 11 0x34ae95529a5145e8a50da1942e85507a0d415e23c3782c9191b21640ab155aaa552aa14c29752ca50ca192322534a614b292520a39461e83c4780cb1923205c0b71682b8558aa1522a0530a50f81e83c8780cc1902f05c0b41642b05506c0d4198320620c01782e0440841001e03a0700d819),(recBits% 11 0x1a594ae94518a2d4528750da1942a84507a0af11e1bc2782c9191b22642ab155aaa530a594a994326644c814e29a530a594828e518a28f41e63c0660cb1943245c0b51682b8568ac1562a8540a714c2943e07b0f21e0340650ba16c2d0580ac1541b0350680cc1902f05c0b41102003e0780d819),(recBits% 11 0xd2ca554a68c517a2d4568750da1942283d06786f05e0323644c8554aa852ea594aa9432864cc899029c534a51492905187a0f31e23c0660ca1923205c0b716c2d45a0ad1582a8548a814e2985287c0f41e4340670cc1943205e0b81682c8580ae1582a8360680c81882f05a0881082003a0700d019)]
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
def z23 : ℕ × Shade := ((recBits% 11 0x1c859021142184104605404604c0540a224248450820d4185049810a212420830c2182300508a0126220430850a4128248470560940d018), 2)
def d23_0 : Data := ⟨![[(2, 3), (6, 5), (7, 8), (4, 1), (3, 6)], [(0, 5), (7, 0), (8, 3), (6, 8), (5, 4)], [(8, 6), (1, 0), (3, 5), (6, 3), (0, 7)], [(8, 8), (7, 1), (2, 6), (5, 5), (4, 3)]], ![[[192], [20, 192]], [[65]], [[66], [264]], [[36]]]⟩
def k23_0 : Cache := ![(recBits% 11 0x1a574aa94d28a3145e8b515a1d4368650ba1542683d06a0af0de0324646c85902ab552aa14c29752a650c919029c534a614a292520a39451e83c8788f0196328648b816e2d4570ac1562a8540a714c2943d0790f01a0330650b816c2d0590ac1541a8330640c01782e05a0881082003a0700d81a),(recBits% 11 0xd2ca574a694518a2f4568a50da1742a84d08a0cf11e13c0646c89902ab554aa14c29752ca50ca192322640a714c296528a39461e63c8788f0196324640b616a2d0568ac1562a8540a714c1f03d87a0f019c330650c81782e85c0b61682c8570ac0d81a0330640c41802f05c0881082003e0740e01b),(recBits% 11 0x34ae94d18a2f45a8ad0ea1b43284507a0cf11e13c1648c8d91321640ab155aa9550a5d4b295528650c9191320530a514728c514798f21e23c0660c91902e05b8b616a2d0570ad1582a8540a714c1f03d8780d019c330650c81782e85c0b015c2b05506c0d41903005c0b41102103c0700d819),(recBits% 11 0x1a594ae95529a3145e8ad0ea1b43285d09a1141de23c3780c9191320558aad552a8530a5d4a193324644c814e29a530a594a292520a394628a3c8788f0194324640b816a2b8560aa1522985287b0f41e43c0670ca1902e85b0b41602b85606c0d41a0330620c01782e05a0880f81e03a0700d019)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B20
