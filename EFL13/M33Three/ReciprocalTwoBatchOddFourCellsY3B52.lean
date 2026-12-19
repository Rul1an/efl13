module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B52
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

def z52 : ℕ × Shade := ((recBits% 11 0x721640b0108a10c2082502604302602c0141281442881071422824c485905208304600a3124244480850a6128248480880a8148260480600b015), 0)
def d52_0 : Data := ⟨![[(1, 5), (4, 4), (0, 7), (7, 2), (8, 8)], [(5, 4), (2, 3), (1, 2), (3, 1), (6, 5)], [(0, 8), (7, 1), (2, 5), (3, 4), (8, 2)], [(7, 8), (4, 2), (8, 6), (5, 5), (6, 4)]], ![[[18]], [[6]], [[9], [260], [17, 260]], [[80], [160], [40, 80]]]⟩
def k52_0 : Cache := ![(recBits% 11 0x1a574a694517a2d45286d0ca1742283505788f05e0324644c85902ac554aa55429852ca554a194326648c814d29852ca494828c5147a0f31e43c0658ca1923205c0b716a2d0570ad1582ac548a614a1f03d87a0f019c330640bc1742c8580aa0d81a8340660c41802e0440841001f03a0700d019),(recBits% 11 0x34b295529a514628bd16a1d43685509a1141e83505786f09e0bc0648c8d91321558aa95429852ea594a193324644c814d296528a414728a3d0798f2198328648b816e2d8570ad1562a4540a60f81e83c8780d019c330640bc1742d85a0b215c2b05506c0cc1902f05c0b41101e03a0700d819),(recBits% 11 0x695529a514568a50da1942e85508a0f419e23c3784f0192323644c81562aa550a614ba9432864cc9191320538a694c296524a414728c3d0798f21e23c0660ca1922e05b8b51682b8568ac1562a8540a714c1f03d0790f01a0338650bc1742e05b0b41642c05706c0d0198320620b81102103c0740e01a),(recBits% 11 0x69652ba534a28bd15a2943a86d0ba1542684506a0af0de13c1648c85562ab554aa54c29752ca54c999029a530a594828e518a28f41e43c0660ca1922e05b0b51682b8560ab1542a4538a50f81ec3d0780d019c3305e0ba1702d0590b015c2a83606a0cc1903105e0b8168220420800f81e03a0700d019)]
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
def z53 : ℕ × Shade := ((recBits% 11 0xe43b05606c041181502602302502881092102824c89890a210414820a2122240440870c21802804a08c1142202904c0900d816), 1)
def d53_0 : Data := ⟨![[(0, 6), (7, 3), (8, 5), (1, 7), (3, 8)], [(4, 5), (8, 4), (7, 7), (6, 0), (5, 6)], [(2, 7), (5, 5), (6, 8), (4, 6), (8, 3)], [(7, 6), (3, 7), (0, 2), (1, 3), (2, 0)]], ![[[9], [258], [24, 258]], [[48], [192], [48, 192]], [[36], [36, 80]], [[10], [10, 132]]]⟩
def k53_0 : Cache := ![(recBits% 11 0x1a574a694518a2f4568a50ea1742684506788f0de13c0648c8d91320556aa95429852ea50ca193324644c814e296528a494828e3d0798f21e23c0658ca1923205c0b716c2d0570ac1562a8540a714c1ec3d0780d019c330650c81782e05b0b41642b8560680cc1903005c0800f81e03a0700d81a),(recBits% 11 0xd2ca554a28c517a2d45286d0ca1542684507a0af11e0323642c81562ab552aa14c29752a650c919129c530a594928e518a28f21e232c650c816e2d85a8b415a2b0558aa15029c530a50f81ec3d0790d019c330650bc1742e0590b01581b0350680cc190310600bc170220420800f81e03a0700d819),(recBits% 11 0x1a574aa94d28a2f45a8ad0ca1742a84507a0d415e23c3782f0192323644c81562ab554aa55429852ea58ca191320538a694a290518a28f41e43c0660cb1943205b8b615c2b4560aa1522a05287a0f21e0340660ca1782e05b0b41642b85606c0d41a0330640c41802f05a0881081f03a0700d81a),(recBits% 11 0xd2ba554a28bd15a2943a8650ba1342283505788f0de13c1648c8d90aac556aa94ba9652a650c9991320538a614b294524a31451e63c8788f019832c650c816c2d45a0ae1582ac550a91502985287c0f41e0338660ca1902f05c0b61682c8580aa0d8190310600b41001f03c0700d019)]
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
def z54 : ℕ × Shade := ((recBits% 11 0x390ac0d8082504604c07604c0541a22442881061422804c485109210308608a01242444808a10c210318510a01141502804c0940d816), 0)
def d54_0 : Data := ⟨![[(3, 3), (6, 8), (7, 5), (8, 7), (2, 1)], [(0, 3), (5, 2), (6, 4), (4, 1), (8, 5)], [(7, 2), (1, 3), (6, 1), (2, 5), (0, 7)], [(3, 4), (8, 1), (1, 6), (4, 7), (7, 3)]], ![[[136], [6, 136]], [[17], [33], [80]], [[66]], [[136], [136, 258], [136, 260]]]⟩
def k54_0 : Cache := ![(recBits% 11 0x1a594aa94d16a2b4528750ca1742a84d07a0af11e1bc0648c8d902ac552a5d4aa9432864cc814e298528a494828e5147a0f31e43c4780cb1943245b0b51682b8568ac1562a8548a814c2943e07b0f419c330650bc1742e05b0b41642c0570ac1541b0350660c41802f05c0841001e03806c0d019),(recBits% 11 0xd2ba554a694517a2d4568a50da1942a84507a0cf11e1bc1780c9191b22640ab155aaa552aa14c29752ca554a191320538a694b294524a41461e83c8780cc1943205c0b716c2d0570ad1542a05387c0f41e43c0680cc1942f05c0b61682c85706a0d0198320620c01782e0440841001f03c0740e01a),(recBits% 11 0x1a594ae95529a514628b515a2943a86d0ca1141e83505788f0de0b24646c8990aab554aa54c29652a650c899029a528a414628a3d0798f21e23c0660cb1923205b0b51682b8568ac15429c530a50f81ec3d0790f01a0330640bc1742e05a0b015c2b0360680c81802f05c0b41102003c06c0d019),(recBits% 11 0x34b295d2aa3145e8a50ea1b42a84d08a0f415e1bc1780c8d91321640aa954a9752ca554a194324644c814e296528a494828e518a28f41e23c0660cb1942e05b0b51682b8568ab1522a0538a614a1f03d0790cc1943205e0b61682c8570ac1541b0350660c41802e0440840f81e03a0700d81a)]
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
def z55 : ℕ × Shade := ((recBits% 11 0xe42c8360210c2082504205409810c0980b0044488108a0d418504a0132214420828c218028c49091120224430850c212c2302604a0900c017), 0)
def d55_0 : Data := ⟨![[(3, 1), (7, 8), (5, 3), (2, 6), (1, 4)], [(0, 5), (7, 1), (8, 4), (1, 6), (2, 3)], [(6, 6), (0, 1), (8, 8), (7, 4), (4, 7)], [(8, 2), (5, 4), (4, 1), (6, 8), (3, 6)]], ![[[6], [40], [6, 40]], [[6], [260], [6, 17]], [[17], [192], [5, 192]], [[24], [40]]]⟩
def k55_0 : Cache := ![(recBits% 11 0x1a594ae94d18a2d4568a50da1942e85509a1141e83505788f0de13c0648c8d902ac556aa94c296528650c9991320534a614b294524a414728c5147a0f31e23c0660cb1702d45a0ad1562a8548a614a1f03d87a0f21a0330650c81742e05a0b015c2b05506a0d0198310600bc1702003e0740d819),(recBits% 11 0xd2ba534a28bd15a1d42e85509a11419e23c3784f0192323644c81562ab554a5d4b294326648c899029c530a594929051ca30f41e63c8788cc196328648c816e2d85a8b415c2b0558aa15229c5307c0f61e83c8780ce198328640bc1702d85a0b21602b0360680cc190310600bc1702003c0700d81a),(recBits% 11 0x69652ba534a28c517a2b45286d0ba1542684505784f0592322642c81562aa552aa14c29652aa50c9992322538a694c296524a41471e63c8788f019832c648c816e2d85a8b415c2b4560ab1542a4540a70f61e83c8780ce198328640ba16c2d0570aa0d81a8340660c81802f05a0881082003c0740e019),(recBits% 11 0x1a574aa94d18a2f45a8ad0ea1b43285d09a1141e833c4784f05e0324646c89902ab554aa55429852ea594a994322640a714c296528a494728c3d0798f01943205c0b716c2d0570ad1582a0538a50f61e4340670ca1902f05b0b41642c05506a0d0198320600bc1702d0440840f81e03a06c0d019)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B52
