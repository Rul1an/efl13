module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B56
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

def z56 : ℕ × Shade := ((recBits% 11 0x720e40b0308a10c12823042044075068891021242283906a0c284504a01322144248310418024848089110218428610a6128240460560900a814), 5)
def d56_0 : Data := ⟨![[(6, 1), (3, 3), (5, 4), (7, 2), (4, 6)], [(1, 4), (0, 2), (6, 8), (3, 7), (8, 0)], [(2, 1), (7, 4), (0, 0), (1, 2), (5, 7)], [(4, 0), (8, 4), (2, 2), (7, 1), (6, 3)]], ![[[24], [48]], [[10], [257]], [[6], [6, 160]], [[192], [192, 260]]]⟩
def k56_0 : Cache := ![(recBits% 11 0x34ae95528a3145e8b515a2943a86d0ca1742684507a0d415e23c2782c9190b20558aa95429652aa50c9992322534a614b292520a39461e63c4660cb1902e05b8b51682b8568aa1502985287a0f019c330650c81742e05b0b41602b05506c0d41a0320620c0178220420800f81e03a0700d819),(recBits% 11 0x34aa94d28a2d4568a50da1942e84505786f05e0324646c85902ac554aa55429852ea594aa94328644c814e29a52ca494828a3d0798f21e23c0650c91902e05b8b616a2d0570ad1582ac548a814e2943e07a0f01a0338650c81782e85c0b61642c05706c0cc1882f05a0841001f03a0700d819),(recBits% 11 0x69652ba554a694517a2d4568750ca1742684506a0af11e1bc0646c89902ac556aa95429852ea58c9992322640a714c296528a494828c514798f21e232c648c816e2d85a8ac1562a8540a614a1f03d0790f01a0338660ca1782e05b0b41642c05506c0d0198320620c01702203e0740e01a),(recBits% 11 0x69652ba554a28c517a2943a8650aa1342283d05784f0592322642c81562aa552aa14c29552864cc919129a530a594a29051ca31451e83c8788cc196328648b816e2d45a0ad1582ac550a915029c530a50f81ec3c8680ce1942f05d0b816c2c8580ae0d81a8340660c81882f05c0b41102103e0700d019)]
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
def z57 : ℕ × Shade := ((recBits% 11 0x3906c1581b0108a1040981101181301502a010920f2844c08310418628850892120228308600a41442804808c114148260340640a814), 0)
def d57_0 : Data := ⟨![[(8, 8), (0, 7), (6, 2), (4, 5), (7, 1)], [(6, 8), (5, 2), (7, 7), (8, 4), (1, 5)], [(2, 2), (6, 3), (5, 1), (3, 8), (1, 7)], [(7, 5), (3, 7), (8, 6), (0, 2), (2, 8)]], ![[[65], [257], [80, 257]], [[34], [34, 192]], [[10], [10, 160]], [[264], [5, 264]]]⟩
def k57_0 : Cache := ![(recBits% 11 0x1a594aa94d18a2f45a8ad0ea1b43285d08a0ef0de0bc0646c8990b20556aa954aa852ea594aa94328644c814e29a52ca514928a3d0790f119832c650c91902e05b0b51682b8568ac1562a8548a814e2943e07a0f21e0340660c81702d85a0b215c2a83606a0cc190310600bc168220420800f81e03a0700d819),(recBits% 11 0x695529a514628b515a2943285d0aa1341e83505788f0de0b24646c81562ab552aa14c295528650c919129a530a594828e5187a0f31e4330658ca1902dc5b0b41582a8548a814e2943e07b0f41e43c0680ce1943205d0b816c2d0590b015c2b05506a0d01903105e0b81682104007c0f01d03806c0d019),(recBits% 11 0x34b295529a514628bd16a2b4368650aa1342283505788f0de13c0648c8d902ac554aa55429852ea594a994326648c814d298528a494828e5147a0f11e0330648c81702dc5a8ad1562a8548a814c2943e07a0f019c330650ba16c2d0590b015c2b0550680cc1882f05c0b41082003e0740e01b),(recBits% 11 0x1a594ae8bd15a2943a86d0ba1542683505788f0de0b24646c8990aac556aa94ba9652a650c9992322640a714d29852ca514928e518798f21e23c0660cb1902dc5b0b515c2b4560ab1542a4538a614a1f03d87a0f019c330640bc1742e05b0b41642b05506c0d01903105e0b41081f03c06c0d019)]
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
def z58 : ℕ × Shade := ((recBits% 11 0xe41c816061041281701a02b0260288909a0e41a830a1932260420830c21822845009011421c310610c0128240440520680c815), 1)
def d58_0 : Data := ⟨![[(3, 8), (6, 3), (2, 7), (5, 5), (8, 0)], [(8, 5), (2, 3), (5, 7), (3, 6), (6, 0)], [(1, 0), (4, 2), (0, 3), (6, 7), (7, 5)], [(8, 7), (0, 5), (7, 2), (4, 4), (1, 3)]], ![[[40], [20, 40], [40, 260]], [[40]], [[18], [18, 65]], [[18]]]⟩
def k58_0 : Cache := ![(recBits% 11 0x1a574aa94d17a2b45286d0ca1742283d06a0af11e1bc2780c8990b20558aad552a9530a5d4a994326648a714d298528a494828e5147a0f21e23c0660ca1702d45a0ae1582ac550a914e2983e07b0f219c328640bc1702d85a0b21602b8560aa0d81a8340660c01782e0440840f81e03a0700d019),(recBits% 11 0x1a594aa94d18a2f45a8750da1942e84d07a0cf09e0bc0646c85902ac554aa55429852ea594a193324644c814d29852ca514828e518a28f41e23c0660c81702dc5a0ae15a2ac550a91502985287c0f21e0338660c81782e85c0b61642c0570ac1541b0340660c81782e05a0881001e03a0700d819),(recBits% 11 0x69652ba554a694518a2f45a8ad14a1d4368650ba1342283505784f05e0323644c8555aaa552aa14ba9652aa50ca192320538a614b292518a28f41e63c8780cc196324640b816e2d85a8b415c2b4560ab1522a0530a50f81e83c0680ce1982e85c0b21602a83606a0d01883005c0881082003e0740e019),(recBits% 11 0xd2ca574aa94d18a2d45686d0ca1742684507788f0de0bc0648c8d90b20558aa55429852ea554a194324644c814d29852ca514928e5147a0f21e23c0658ca1923205c0b716c2d45a0ac1562a8548a814e2943e07a0f21a0330650c81702d0590ae1541a8330640c41802f05a0841001f03c0740e019)]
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
def z59 : ℕ × Shade := ((recBits% 11 0x6c158184504604c08808c05402224408450820e2804cc85109210418820c314428450092114220428840c218029050092118228440540a412818), 1)
def d59_0 : Data := ⟨![[(1, 8), (5, 0), (7, 6), (8, 7), (6, 3)], [(7, 8), (1, 0), (5, 2), (8, 5), (0, 6)], [(2, 6), (0, 8), (7, 7), (4, 4), (6, 0)], [(2, 7), (8, 8), (4, 6), (6, 4), (3, 0)]], ![[[66], [258]], [[34]], [[5], [17]], [[264], [17, 264], [20, 264]]]⟩
def k59_0 : Cache := ![(recBits% 11 0x69652aa534a28c516a2b4528650ba1341e83505786f05e0324646c81562ab552aa14ba9552864cc9191320530a594828e518a28f41e63c8660ca1902e05b8b61682b8568ac15029c5287b0f41e43c0680ce198328640bc1742e05b0b215c2b05506c0d4198310600bc1702d0440841001f03a0700d819),(recBits% 11 0x34b295529a514628ad14a1d43285507a0d415e23c3782c9191b21558aa954a9852ea594a994326648c899029c534a614a28e518a28f41e63c4660cb1923205c0b716a2d0570aa1502985287c0f61e83c8780d0198328640bc1742d0580ae1582a8350680c81802e05a0881082003c0700d819),(recBits% 11 0x69652aa534a28c517a2d4568750da1942e85509a1141e82bc3782f0192323642c81562ab552aa14c29752a648c899029a52ca514828e5147a0f21e0330658c91902e05b0b515c2b4560ab1542a4540a714a1f03d0790f01a0330650bc1702d85a0b21541b0350680cc1883005e0b41102104007c0e01b),(recBits% 11 0x695528a3145e8b50ea1b43285509a1141e82bc4784f05e0324646c8990b20556aa954aa8530a5d4b295328644c814e29852ca494728c5147a0f31e032c650c91702d85a8ae15a2b0558aa1522a0538a614a1ec3c8780d019c3285e0ba16c2d0590b01581a8330640c01782e05a0881082003e0700d81a)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B56
