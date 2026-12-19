module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B68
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

def z68 : ℕ × Shade := ((recBits% 11 0x390ec042284302a04c0880b01181301502a0110a12422840a11412804c89810b20c288508a0124224430850c21802884a0921182202a04e0640c014), 3)
def d68_0 : Data := ⟨![[(3, 1), (5, 5), (0, 7), (6, 0), (8, 2)], [(4, 1), (8, 5), (3, 0), (5, 8), (7, 4)], [(1, 1), (8, 4), (2, 6), (7, 5), (0, 2)], [(6, 2), (7, 1), (1, 5), (4, 4), (2, 8)]], ![[[40], [40, 260]], [[48]], [[5]], [[20], [66]]]⟩
def k68_0 : Cache := ![(recBits% 11 0x34ae95529a2d4568a50da1742a84506a0af11e13c1780c9191b22640aad552a9530a5d4aa94328644c814e29852ca514928c5147a0f21e0330658b816e2d85a0ad1582a8548a814a1f03d87a0f219c330650c81782e85c0b61682c8580aa0d81a8340660c41802e0440841001f03c0740e01a),(recBits% 11 0xd2ca574a28c517a2943a86d0ca1542684507a0af0de13c1780c8990b20556aa55429752ca554a194326648c894e29852ca514828e518a28f41e2330648c816c2d45a0ae1582ac550a914e2985287c0f61e4340670cc1942f05d0b816c2c8580ae0d4198320620b8168220420800f81e03a0700d81a),(recBits% 11 0x69652ba514628bd14a1d43686508a0f415e23c1780c9191321640aa954aa8530a554a194326648c899029c534a614b29051ca28f41e63c8788f019832c650c91902e05b8b415a2b0558a814c2943e07b0f41e43c0670ca1902f05d0b615c2b05506c0d41a03005e0b81682204207c0e01a),(recBits% 11 0x1a594ae95529a5145e8b515a2943a86d0ba1542684507a0d415e23c3784c9191b22640ab155aaa52ea594a194324644a694b29251ca30f41e43c4780cc196328648c816c2d45a0ae15a2ac548a814e2985287c0f41e43c0660ca1782d85a0b21582a8360660c81802f05c0b41081f03c0700d819)]
theorem table68_0 : correct roots z68.1 d68_0 k68_0 = true := by decide +kernel
theorem single68_0 : fast roots z68.1 z68.2 d68_0 k68_0 1 = true := by decide +kernel
def q68_0 := quick z68.1 z68.2 d68_0 k68_0 2
theorem step68_0_0 : (pairRows.take 40).all q68_0 = true := by decide +kernel
theorem step68_0_1 : ((pairRows.drop 40).take 40).all q68_0 = true := by decide +kernel
theorem step68_0_2 : (((pairRows.drop 40).drop 40).take 40).all q68_0 = true := by decide +kernel
theorem step68_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q68_0 = true := by decide +kernel
theorem double68_0 : fast roots z68.1 z68.2 d68_0 k68_0 2 = true := by
  change pairRows.all q68_0 = true
  apply joinRows 40 step68_0_0
  apply joinRows 40 step68_0_1
  apply joinRows 40 step68_0_2
  exact step68_0_3
theorem checked68_0 : check roots z68.1 z68.2 d68_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table68_0 single68_0 double68_0
theorem pass68 : certify roots z68.1 z68.2 d68_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked68_0,Bool.and_self]
  · decide +kernel
theorem ready68 : ready (base roots) (OddTwo.Small.colour z68.1) z68.2 := word lab tri pass68
def z69 : ℕ × Shade := ((recBits% 11 0xe41b0508a10c2082701602282502a0110a20424841079402644c48490820c414820c11802404488610818c2904a0901182282804a0680c818), 0)
def d69_0 : Data := ⟨![[(6, 5), (0, 4), (2, 2), (8, 1), (7, 6)], [(1, 6), (3, 5), (6, 2), (0, 1), (7, 4)], [(5, 8), (8, 6), (1, 4), (7, 1), (2, 3)], [(4, 7), (6, 8), (5, 6), (3, 4), (8, 5)]], ![[[132], [132, 257]], [[9], [10]], [[36], [260], [10, 260]], [[24], [264], [24, 33]]]⟩
def k69_0 : Cache := ![(recBits% 11 0x69652aa534a28c515a2943a8650ba1542683d05786f09e0b23644c85902ab554aa55429752a650c919129c534a614b292520a38f41e63c8788f019832c650c91902e05a8b415c2b4558aa1522a05387c0f61e83c8780d019c3205e0ba1702d8580ae1541b0340660c81883005a0881081f03c0740e019),(recBits% 11 0x1a594ae95528a3145e8b515a2943a86d0ca1742683d06a0af0de0bc0646c8990b20556aa95429752ca50ca191320538a694b292518a28f41e63c8788f019832c650c81702d85a8b415c2b4558a914e2943e07b0f41e0338660ca1902f05d0b81642b85606c0d01882d0440841001f03a06c0d019),(recBits% 11 0x34b295d2aa5145e8b50ea1b42a84507a0af11e13c1780c9191321554aa55429652aa50ca192322640a694b294524a414728c514798f21e2330658ca1922d85a8ae15a2ac548a814e2983e07b0f41e4338650c81782e85b0b41642c0570aa0d8198320620c01782e05a0840f81e03806c0d019),(recBits% 11 0x34aa94d17a2d45286d0ca1742a84507a0d415e23c3784f0192323642ab1552a9550a5d4b295528650c999229c534a614a292520a38f41e63c4660c91902e05b8b51682b8568ab1542a0530a50f81e8340660ca1742e05b0b21602b0360680cc1903105e0b8168220420800f81d03806c0d019)]
theorem table69_0 : correct roots z69.1 d69_0 k69_0 = true := by decide +kernel
theorem single69_0 : fast roots z69.1 z69.2 d69_0 k69_0 1 = true := by decide +kernel
def q69_0 := quick z69.1 z69.2 d69_0 k69_0 2
theorem step69_0_0 : (pairRows.take 40).all q69_0 = true := by decide +kernel
theorem step69_0_1 : ((pairRows.drop 40).take 40).all q69_0 = true := by decide +kernel
theorem step69_0_2 : (((pairRows.drop 40).drop 40).take 40).all q69_0 = true := by decide +kernel
theorem step69_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q69_0 = true := by decide +kernel
theorem double69_0 : fast roots z69.1 z69.2 d69_0 k69_0 2 = true := by
  change pairRows.all q69_0 = true
  apply joinRows 40 step69_0_0
  apply joinRows 40 step69_0_1
  apply joinRows 40 step69_0_2
  exact step69_0_3
theorem checked69_0 : check roots z69.1 z69.2 d69_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table69_0 single69_0 double69_0
theorem pass69 : certify roots z69.1 z69.2 d69_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked69_0,Bool.and_self]
  · decide +kernel
theorem ready69 : ready (base roots) (OddTwo.Small.colour z69.1) z69.2 := word lab tri pass69
def z70 : ℕ × Shade := ((recBits% 11 0x1b0308e0840981101a02b02602a091021142083ca11322624c085108184304510a0110214420610c01482804a0921202202a0520980d015), 1)
def d70_0 : Data := ⟨![[(6, 3), (0, 5), (4, 2), (5, 8), (8, 7)], [(2, 6), (5, 7), (7, 5), (3, 2), (4, 8)], [(8, 4), (0, 7), (1, 0), (7, 2), (2, 8)], [(6, 8), (1, 2), (8, 5), (7, 7), (3, 0)]], ![[[33], [18, 33]], [[20], [40], [48]], [[5], [6], [5, 258]], [[66], [264], [18, 264]]]⟩
def k70_0 : Cache := ![(recBits% 11 0x1a554a694517a2d4568a50da1942e84507a0af11e1bc2782c9191321640ab155aaa552aa14c29752ca54ca193322538a694c292520a38f41e23c0660ca1902e05b0b51682b8560ab1542a45387c0f61e4340670c81742d85a0b21602a83606a0d0198320620c01782d0440841001f03c0740e019),(recBits% 11 0x695529a514628bd16a2b43a86d0ca1742a84d08a0f419e23c3782c9191b20558aa55429852ea54c9992322640a714d296528a494828e518a28f31e4330640b816e2d8570ad1582a8548a814e2943d0790f019c3285d0b81682c0570ac1541b0340660c41782e05a0881082003e0740d81a),(recBits% 11 0xd2ba554a68bd16a2b43a86d0ba1342283bc4784f05e0324644c85562aa552aa14b295528650c9992322538a694b294524a41451e83cc790f11e0330658ca1923205b8b51682b8568ab1542a4540a714a1f03d87a0f21e0338660ca1902f05d0b41642c0570aa0d81a8330640c41802f04207c0d819),(recBits% 11 0x1a574a68c517a2b4528750da1542684506a0af11e13c1648c8990b20554aa55429852ca554a194326648c894e29a520a39461e83cc790f11e032c648c816e2d85a8b415c2b4560aa1522a0538a614a1ec3d0790f01a0338650c81782e05a0b21602b8560aa0d41a0320600bc1702d0440841001e03a0700d819)]
theorem table70_0 : correct roots z70.1 d70_0 k70_0 = true := by decide +kernel
theorem single70_0 : fast roots z70.1 z70.2 d70_0 k70_0 1 = true := by decide +kernel
def q70_0 := quick z70.1 z70.2 d70_0 k70_0 2
theorem step70_0_0 : (pairRows.take 40).all q70_0 = true := by decide +kernel
theorem step70_0_1 : ((pairRows.drop 40).take 40).all q70_0 = true := by decide +kernel
theorem step70_0_2 : (((pairRows.drop 40).drop 40).take 40).all q70_0 = true := by decide +kernel
theorem step70_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q70_0 = true := by decide +kernel
theorem double70_0 : fast roots z70.1 z70.2 d70_0 k70_0 2 = true := by
  change pairRows.all q70_0 = true
  apply joinRows 40 step70_0_0
  apply joinRows 40 step70_0_1
  apply joinRows 40 step70_0_2
  exact step70_0_3
theorem checked70_0 : check roots z70.1 z70.2 d70_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table70_0 single70_0 double70_0
theorem pass70 : certify roots z70.1 z70.2 d70_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked70_0,Bool.and_self]
  · decide +kernel
theorem ready70 : ready (base roots) (OddTwo.Small.colour z70.1) z70.2 := word lab tri pass70
def z71 : ℕ × Shade := ((recBits% 11 0x1c8560e1041181502181300502a0111a0c284504a0131260414508921222404508610a188308520a0124228440540a4140260480680c817), 0)
def d71_0 : Data := ⟨![[(2, 1), (3, 4), (1, 3), (7, 2), (6, 6)], [(8, 7), (1, 8), (7, 6), (0, 4), (4, 1)], [(6, 1), (5, 5), (8, 3), (0, 7), (2, 4)], [(6, 4), (7, 7), (4, 8), (8, 6), (5, 1)]], ![[[6], [6, 40], [6, 136]], [], [[36], [36, 264]], [[80], [33, 80], [80, 264]]]⟩
def k71_0 : Cache := ![(recBits% 11 0x34b295d2aa3145a8ad0ea1b42e85509a1141e83505784f05e0324642c81562aa550a614b295326648c899029a52ca514728c5147a0f31e43c4780cc1943205c0b716c2d4570ad1542a0538a614a1ec3d0780d019c330650bc16c2d0590b01582a83606a0c81883005e0b41081f03a0700d81a),(recBits% 11 0x1a574aa94d18a2f45a8ad0ea1b43284d07a0cf11e1bc1780c9191b21640ab155aa8530a5d4aa94326648c894e29a530a514928e518a28f31e43c4780cc196328648c81702dc5b0b515c2b0550a914c2943d8790f019c330650c81742e05a0ae1582a83606a0d01882f05c0b41102103c0740d819),(recBits% 11 0x34b295d29a2f4568a50ea1b42a84d06a0af11e1bc2648c8d902ac556aa954aa852ea594aa94328648c894e29a530a594928e5187a0f31e43c0660cb1943205b0b415a2b0550a914e2943e07b0f41e43c0670cc1902f05d0b816c2d0590ac1541b0340660c81882f05a0841001f03c06c0d019),(recBits% 11 0x695529a514628b515a2943a8650ba1542683d06a0af11e1bc2646c89902ac556aa14c29752ca50ca19329c534a614b292520a39461e63c4780cb194324640b716c2d0568ac15629c530a50f81e43c0680ce1943205e0ba16c2d0590b01582a83606a0d0190310600bc1702d0440800f81e03a0700d019)]
theorem table71_0 : correct roots z71.1 d71_0 k71_0 = true := by decide +kernel
theorem single71_0 : fast roots z71.1 z71.2 d71_0 k71_0 1 = true := by decide +kernel
def q71_0 := quick z71.1 z71.2 d71_0 k71_0 2
theorem step71_0_0 : (pairRows.take 40).all q71_0 = true := by decide +kernel
theorem step71_0_1 : ((pairRows.drop 40).take 40).all q71_0 = true := by decide +kernel
theorem step71_0_2 : (((pairRows.drop 40).drop 40).take 40).all q71_0 = true := by decide +kernel
theorem step71_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q71_0 = true := by decide +kernel
theorem double71_0 : fast roots z71.1 z71.2 d71_0 k71_0 2 = true := by
  change pairRows.all q71_0 = true
  apply joinRows 40 step71_0_0
  apply joinRows 40 step71_0_1
  apply joinRows 40 step71_0_2
  exact step71_0_3
theorem checked71_0 : check roots z71.1 z71.2 d71_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table71_0 single71_0 double71_0
theorem pass71 : certify roots z71.1 z71.2 d71_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked71_0,Bool.and_self]
  · decide +kernel
theorem ready71 : ready (base roots) (OddTwo.Small.colour z71.1) z71.2 := word lab tri pass71
def batch : Palette := [z68, z69, z70, z71]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready68
  · exact ready69
  · exact ready70
  · exact ready71
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B68
