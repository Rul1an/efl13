module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y3.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0x1c85907205808470460840a812a05402224428490820f28450499109210418820c11442804988a112220430850c21802504808c0940c814), 0)
def d16_0 : Data := ⟨![[(5, 4), (0, 7), (1, 1), (6, 2), (8, 5)], [(4, 1), (7, 4), (2, 6), (3, 7), (8, 2)], [(7, 1), (8, 4), (6, 7), (4, 8), (0, 3)], [(1, 4), (3, 1), (7, 2), (2, 7), (6, 8)]], ![[[34], [65], [34, 65]], [[136], [48, 136]], [[17]], [[6], [6, 264]]]⟩
def k16_0 : Cache := ![(recBits% 11 0x1a574aa94d28a2f45a8ad14a1b42e85508a0f415e23c2782f0192323644c85562ab554aa55429752ca554a194324644c814e296528a39451e83c8788cb1943245c0b716c2d4570ad1522a05387c0f61e83c8780d019c330650c81742d85a0b21602b83606a0cc1903105e0b41101f03c0740e019),(recBits% 11 0x1a554a694517a2b45286d0ba1542283d06a0af11e1bc2780c9191b22640ab15429852ea50ca193322538a694c296528a494828e518a28f31e43c4660ca1923205c0b716a2d0570ac1562a8548a814c2943e07a0f21a0338650bc1742e05b0b21602b8360680cc1902f05c0b41081f03c0740e01a),(recBits% 11 0x34b295528a2f45a8a50ea1b43285508a0f415e23c3782c8d91321558aad552a9530a5d4b295328644c814d296528a414628a3d0790f11e0330658ca1923205c0b616a2d0570ad1562a8540a714c2943d0790f01a0330650c81782e05b0b415c2a83606a0d0198320600bc1702d0440841001f03c0700d81a),(recBits% 11 0x695d2aa514628b515a2943a86d0ca1742684507a0d415e1bc1780c9191b21640ab155aa8530a554a193324644c814d29852ca414728c5147a0f31e23c0660cb1943205b0b51682b8560ab1522a0538a614a1f03d87a0f01a0330650c81782e85c0b61642c0570ac0d81a8340620c01682203e0740d819)]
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
theorem pass16 : certify roots z16.1 z16.2 d16_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked16_0,Bool.and_self]
  · decide +kernel
theorem ready16 : ready (base roots) (OddTwo.Small.colour z16.1) z16.2 := word lab tri pass16
def z17 : ℕ × Shade := ((recBits% 11 0x1c856061142082304205c0680b0114022244288108a0e418508a09402644c48490820830c508a0124218428500921142202804e0680c818), 0)
def d17_0 : Data := ⟨![[(2, 8), (1, 6), (4, 5), (6, 4), (7, 3)], [(6, 5), (1, 4), (8, 6), (5, 7), (3, 2)], [(0, 4), (7, 8), (2, 5), (8, 1), (4, 6)], [(3, 4), (6, 8), (0, 2), (5, 5), (7, 6)]], ![[[66], [20, 66], [48, 66]], [[264], [6, 264], [36, 264]], [[20], [9, 20]], [[9], [33], [9, 160]]]⟩
def k17_0 : Cache := ![(recBits% 11 0x1a594ae94d28a2f45a8ad0ea1b43284d08a0f41a82bc2782f0191b22642c8155aaa552aa14ba9652a650c8990298528a494728c5147a0f31e232c650c91902e05b0b515c2b4560aa1522a0538a50f81ec3c8780d019c3285e0ba1682c0560aa0d81a8340640c41802f05c0881082003a0700d81a),(recBits% 11 0xd2ba534628bd15a2943a86d0aa1341a82bc4786f09e0b24644c85902aa552aa14ba9652aa50ca192322538a694c292520a39461e83c8788f0194324640b816c2d0570ac1542a4530a50f61e83c8780d019c330650c81742e05a0b21602b8560aa0d41a0320600bc1702d0440800f01d03806c0d019),(recBits% 11 0x1a594a694518a2b4528750ca1542683d06788f0de13c0648c89902ac556aa95429852ea50c9992322640a714d29852ca514928e518798f21e0330658ca1923205c0b716a2b8568ac1562a8540a714c1ec3d0790f01943205d0b816c2d0580ae1581b0340660c81883005e0881081f03c0740e01a),(recBits% 11 0x69652aa534628bd16a2b4528750da1942a84d08a0d415e1bc2780c8990b20556aa954a9752aa50ca193324640a714d298528a494828a3d0790f0198328648b816c2d4570ac1562a8530a50f81ec3d0790d019c330650c81782e85b0b41642c0560aa0d81a8340660c4180220420800f81e03a0700d019)]
theorem table17_0 : correct roots z17.1 d17_0 k17_0 = true := by decide +kernel
theorem single17_0 : fast roots z17.1 z17.2 d17_0 k17_0 1 = true := by decide +kernel
def q17_0 := quick z17.1 z17.2 d17_0 k17_0 2
theorem step17_0_0 : (pairRows.take 40).all q17_0 = true := by decide +kernel
theorem step17_0_1 : ((pairRows.drop 40).take 40).all q17_0 = true := by decide +kernel
theorem step17_0_2 : (((pairRows.drop 40).drop 40).take 40).all q17_0 = true := by decide +kernel
theorem step17_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q17_0 = true := by decide +kernel
theorem double17_0 : fast roots z17.1 z17.2 d17_0 k17_0 2 = true := by
  change pairRows.all q17_0 = true
  apply joinRows 40 step17_0_0
  apply joinRows 40 step17_0_1
  apply joinRows 40 step17_0_2
  exact step17_0_3
theorem checked17_0 : check roots z17.1 z17.2 d17_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17_0 single17_0 double17_0
theorem pass17 : certify roots z17.1 z17.2 d17_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked17_0,Bool.and_self]
  · decide +kernel
theorem ready17 : ready (base roots) (OddTwo.Small.colour z17.1) z17.2 := word lab tri pass17
def z18 : ℕ × Shade := ((recBits% 11 0x721640b0560611c12810c0941a1041a5009893020e28449090114218428840c4184290510a0124240460540a41402604806c0b015), 0)
def d18_0 : Data := ⟨![[(6, 5), (2, 2), (3, 1), (7, 7), (8, 3)], [(7, 6), (4, 8), (0, 3), (6, 2), (1, 5)], [(5, 3), (8, 2), (1, 6), (0, 1), (6, 7)], [(3, 4), (8, 7), (7, 3), (4, 2), (5, 1)]], ![[[132]], [[18], [65], [18, 192]], [[33], [258], [33, 258]], [[40]]]⟩
def k18_0 : Cache := ![(recBits% 11 0x695d29a5145e8b514a1b42e85508a0f41a82bc4784f0592322642c81562a9550a614a194326644a714d29852ca494828e5187a0f31e43c4780cc1963205c0b716c2b8568ac1562a8548a714c2943e07b0f21e0340660c81742e05b0b41642c0570ac1541b0330640c41802e0440841001e03a0700d819),(recBits% 11 0x1a594ae95528a3145e8b515a294368650ba1542684506a0af11e13c1648c8d912ac556aa954a9852ea594a994324640a614b294524a28f41e63c8780cc194324640b716c2d45a0ad1582ac550a91502985287c0f61e8340670cc1902e85a0b21602a8350680cc1903005c0b41082003c0740e01a),(recBits% 11 0x1a594ae95528a3145e8b514a1d42a84d07a0af0de13c1780c9191b22642ab155aaa552aa14c29652aa50c9191320534a594a28e518a28f41e63c8788cc1963285c0b716c2d4570ad15629c5307c0f61e43c0670cc1943205e0ba16c2c8570ac1541a8330640c41782e05a0881081f03c0740d019),(recBits% 11 0x69652ba554628bd16a1b43285509a1141e82bc4786f0591b21640ab155aa952ea554a192322640a714d29852ca514929051ca31451e43c4780ca1922dc5b0b51682b4560ab15029c5287c0f41e4340660c81782d85a0b215c2b03606a0d01883005e0b81102104007c0f01d03806c0d019)]
theorem table18_0 : correct roots z18.1 d18_0 k18_0 = true := by decide +kernel
theorem single18_0 : fast roots z18.1 z18.2 d18_0 k18_0 1 = true := by decide +kernel
def q18_0 := quick z18.1 z18.2 d18_0 k18_0 2
theorem step18_0_0 : (pairRows.take 40).all q18_0 = true := by decide +kernel
theorem step18_0_1 : ((pairRows.drop 40).take 40).all q18_0 = true := by decide +kernel
theorem step18_0_2 : (((pairRows.drop 40).drop 40).take 40).all q18_0 = true := by decide +kernel
theorem step18_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q18_0 = true := by decide +kernel
theorem double18_0 : fast roots z18.1 z18.2 d18_0 k18_0 2 = true := by
  change pairRows.all q18_0 = true
  apply joinRows 40 step18_0_0
  apply joinRows 40 step18_0_1
  apply joinRows 40 step18_0_2
  exact step18_0_3
theorem checked18_0 : check roots z18.1 z18.2 d18_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table18_0 single18_0 double18_0
theorem pass18 : certify roots z18.1 z18.2 d18_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked18_0,Bool.and_self]
  · decide +kernel
theorem ready18 : ready (base roots) (OddTwo.Small.colour z18.1) z18.2 := word lab tri pass18
def z19 : ℕ × Shade := ((recBits% 11 0x360e114128210260440680ac094128150088910a11420830a09402624288490820c410610c1140228440850c41802984a08c114220250480680c816), 3)
def d19_0 : Data := ⟨![[(4, 1), (7, 5), (3, 8), (6, 0), (1, 2)], [(2, 7), (8, 1), (7, 2), (0, 0), (1, 8)], [(7, 8), (4, 2), (8, 7), (5, 4), (6, 1)], [(8, 2), (6, 6), (2, 1), (3, 7), (0, 8)]], ![[[10], [24], [24, 66]], [], [[160], [192], [17, 192]], [[257], [40, 257]]]⟩
def k19_0 : Cache := ![(recBits% 11 0xd2ca574a694518a2f45a8a50da1942e85509a1141e83505788f09e0324646c89902ac556aa14c29752ca50ca192322530a594a29251ca28f41e63c8788cc1963245c0b616a2d0568ac1542a0538a614a1f03d8680ce1942e85c0b61642c0570ac0cc190310600b81682104007c0f01d03806c0d019),(recBits% 11 0x69652ba554a28c517a2d4368650aa1341e82bc4786f05e0324646c85562ab552aa14c29752a650c9992322640a694c296524a394628a3d0798f21e23c0660cb1943205c0b616a2b4560ab1542a4530a50f81ec3d0790f019c330650ba1702d85a0b215c2b0340660c81882f05c0b41082003e0740d81a),(recBits% 11 0x696529a514628bd15a2943a86d0ba1542684506a0af09e0b24642ab155aaa552a614ba9652a64cc919029a52ca514828e518a28f41e43c0650c91902e05b0b51682b8560ab1542a4538a50f81ec3d0780d019c3305e0b81682c8580aa0d81a8340660c81883005e0b8168220420800f81e03a06c0d019),(recBits% 11 0x1a594aa94d18a2f4568750da1942e84507788f0de13c0648c8990b20558aa95429852ea554a194326648c814e298528a414728a3d0798f21e0330648c81702dc5a8b415c2b4560ab1542a0538a60f81e83c8780ce1943205e0ba1702d85a0ae1582a8360680cc1902f05c0b41102103c0700d019)]
theorem table19_0 : correct roots z19.1 d19_0 k19_0 = true := by decide +kernel
theorem single19_0 : fast roots z19.1 z19.2 d19_0 k19_0 1 = true := by decide +kernel
def q19_0 := quick z19.1 z19.2 d19_0 k19_0 2
theorem step19_0_0 : (pairRows.take 40).all q19_0 = true := by decide +kernel
theorem step19_0_1 : ((pairRows.drop 40).take 40).all q19_0 = true := by decide +kernel
theorem step19_0_2 : (((pairRows.drop 40).drop 40).take 40).all q19_0 = true := by decide +kernel
theorem step19_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q19_0 = true := by decide +kernel
theorem double19_0 : fast roots z19.1 z19.2 d19_0 k19_0 2 = true := by
  change pairRows.all q19_0 = true
  apply joinRows 40 step19_0_0
  apply joinRows 40 step19_0_1
  apply joinRows 40 step19_0_2
  exact step19_0_3
theorem checked19_0 : check roots z19.1 z19.2 d19_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table19_0 single19_0 double19_0
theorem pass19 : certify roots z19.1 z19.2 d19_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked19_0,Bool.and_self]
  · decide +kernel
theorem ready19 : ready (base roots) (OddTwo.Small.colour z19.1) z19.2 := word lab tri pass19
def batch : Palette := [z16, z17, z18, z19]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready16
  · exact ready17
  · exact ready18
  · exact ready19
end EFL13M33Three.QuadNine.OddFour.Cells.Y3.B16
