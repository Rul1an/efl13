module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B80
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z80 : ℕ × Shade := ((recBits% 11 0xe81a810ce054098110160230a61090d10a20420604c012220c414820c2182300510a1124240450870c214828846050098120190300540700d), 3)
def d80_0 : Data := ⟨![[(1, 8), (2, 7), (7, 4), (3, 0), (8, 6)], [(7, 7), (8, 0), (6, 8), (4, 5), (5, 1)], [(6, 2), (3, 7), (7, 6), (8, 4), (5, 0)], [(6, 6), (0, 1), (8, 5), (2, 4), (1, 2)]], ![[[258], [72, 258], [129, 258]], [[48], [144], [48, 68]], [[40], [72], [72, 129]], [[3], [5], [3, 36]]]⟩
def k80_0 : Cache := ![(recBits% 11 0x686d0ca1141e835055a8b4d68aac552aa14c297528a25432853c878cf11e13c05b0b49682b0558aa14929051ca28f41e63c8780ca1923205c0b716c2d0570ad1562a4540a714c1f03d0790f019c330640bc1702d8590b01582a8360680cc1882f05c0b4110210400740e01b03204808810),(recBits% 11 0x68750da1942684507a0ab5168aac556aa954a9752ca5544a8850e78cf09e02d85acb49682b055caa149290518790f1196328648c816c2d45a0ad1582ac550a814c2943e07a0f21e0340660ca1902f05c0b41642b8560aa0d41a0330640c41782e05a0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0x1a1d43285509a0f41a82ad45a6b45682ac556aa14c29752aa514428650a78cf11e12d85a8ab9562aa524a41471e63c8780cb1902dc5b0b51682b0558aa15029c530a50f81ec3d0680ce1943205d0b816c2d0590ae1582a83606a0d0190310600bc168220420800f81e03a0700d81a0260480800f),(recBits% 11 0x686d0ba15426845055a8b4d692d15a0ab155aaa552aa14c296528a254428750a790f19e23c25b0b51692b0558aa94929051c7a0f31e43c4780cc196328648b816a2d0560ab1542a4540a714a1ec3d0790f01a0330650ba1702d85a0b215c2a8350680c81883005a0800f81e03606409011)]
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
theorem pass80 : certify roots z80.1 z80.2 d80_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked80_0,Bool.and_self]
  · decide +kernel
theorem ready80 : ready (base roots) (OddTwo.Small.colour z80.1) z80.2 := word lab tri pass80
def z81 : ℕ × Shade := ((recBits% 11 0xe81a855021840a81301a02c0461490d112214248410212124044c828c1180288500921222284488810e188308600a41182282b04c0640680c), 6)
def d81_0 : Data := ⟨![[(8, 0), (6, 1), (7, 7), (4, 2), (5, 4)], [(7, 0), (4, 1), (8, 3), (3, 2), (0, 5)], [(8, 4), (6, 7), (1, 5), (5, 1), (2, 3)], [(3, 0), (2, 7), (7, 3), (8, 8), (1, 1)]], ![[[96], [24, 96], [96, 144]], [[129], [72, 129]], [[34], [20, 34]], [[10], [10, 132]]]⟩
def k81_0 : Cache := ![(recBits% 11 0x343a86d0ca17426845065a8b45682ac556aa55429852ea554a289510a14f19e22d85acb51682b055cab15429251ca28f21e23c0658ca1923205b8b616a2d0568ab1542a0538a614a1f03c8780cc1943205e0b816c2c8570ac1541b0350680cc1903005e0b81682204007c0f01d03806c0d0130240440800f),(recBits% 11 0x343a86d0ba15422835055a8b4d692ac554aa54ba9652aa21439e43c6788f096c2d25a0ac1572ac554aa14728c5147a0f31e0328648c81702dc5b0b51682b8568ac1562a8540a714c2943e07a0f01a0338660c81782e85c0b015c2a8360680cc1902f05c0b41102003e0780e01b0340480800f),(recBits% 11 0xd0ea1b42e84d08a0eb5169ad25a2b41562ab554aa55429752aa5144a8750ca14f21e23c05acb51682ae558aa14929051ca28f21e23c0660c91902d85a8b415c2a8548a714c2943e07b0f41e0338660ca1782e85b0b41642c0570ac1541b0350660c81883005e0b81081f03c0700d81a0320480800f),(recBits% 11 0x68650ba1542683d055a8b45682ac556aa54c297528a21432853c878cf11e12d85acb49582ac550a494828e518a28f41e63c4780cc196328648b816e2d85a0ad1582a8548a714c2943e07b0f41a0338660c81742e05b0b21602b8560aa0d0198310600bc170210400780e81c0360480800f)]
theorem table81_0 : correct roots z81.1 d81_0 k81_0 = true := by decide +kernel
theorem single81_0 : fast roots z81.1 z81.2 d81_0 k81_0 1 = true := by decide +kernel
def q81_0 := quick z81.1 z81.2 d81_0 k81_0 2
theorem step81_0_0 : (pairRows.take 40).all q81_0 = true := by decide +kernel
theorem step81_0_1 : ((pairRows.drop 40).take 40).all q81_0 = true := by decide +kernel
theorem step81_0_2 : (((pairRows.drop 40).drop 40).take 40).all q81_0 = true := by decide +kernel
theorem step81_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q81_0 = true := by decide +kernel
theorem double81_0 : fast roots z81.1 z81.2 d81_0 k81_0 2 = true := by
  change pairRows.all q81_0 = true
  apply joinRows 40 step81_0_0
  apply joinRows 40 step81_0_1
  apply joinRows 40 step81_0_2
  exact step81_0_3
theorem checked81_0 : check roots z81.1 z81.2 d81_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table81_0 single81_0 double81_0
theorem pass81 : certify roots z81.1 z81.2 d81_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked81_0,Bool.and_self]
  · decide +kernel
theorem ready81 : ready (base roots) (OddTwo.Small.colour z81.1) z81.2 := word lab tri pass81
def z82 : ℕ × Shade := ((recBits% 11 0x1d0150a194318130160230a61088509211420819029823026009011122041461892112220430840c21802884a0921182284405409c0d80c), 2)
def d82_0 : Data := ⟨![[(7, 8), (1, 0), (8, 5), (5, 6), (3, 7)], [(8, 0), (0, 4), (1, 7), (6, 8), (3, 5)], [(7, 3), (8, 8), (6, 6), (4, 1), (2, 5)], [(7, 4), (4, 5), (2, 1), (8, 7), (6, 0)]], ![[[40]], [[9], [10]], [[68], [48, 68]], [[132], [144]]]⟩
def k82_0 : Cache := ![(recBits% 11 0x1a1d43685509a1141a82ad45a6b4955aaa552a5d4b295512a1d431e23c2780b596a2d25a0ac1572ac554aa14929051ca31451e83c8788ca1902e05b0b51682b8560aa1522985287b0f41e43c0680ce198328640bc1702d0580ae1582a8350680c81802f05c0881082003a0700d8190260480880f),(recBits% 11 0x68750da17426845075a8b4d692d1556aa954aa8530a5d4aa94512a2143a853c8784f016a2d25a0ac1562aa550a494728a3d0790f11e032c650c91702dc5b0b415c2b4558aa15029c5287b0f41e43c0680ce198328640bc1742d85a0b21602a8350640bc1682203e0780e81c03604c0900f),(recBits% 11 0x68750da1942a84d08a0eb51692d1558aad552a952ea594aa89510a18f21e33c2780b61692d055caa949290518a28f41e43c0660cb194324640b716c2d45a0ae15a2b0558a814e2985287c0f41e4330650c81782d85a0b215c2b05506c0d41a0330640c41802f05a0841001e03806c0d0190260440800f),(recBits% 11 0x343a8650ba1542683d06a0ab4d692ac556aa954a9852aa254428750c788f09e02d65a4b41572aa550a414728c5147a0f31e43c0658ca1923205c0b716a2b8568ac1562a8548a814e2943e07b0f41e0340670c81782e85c0b41642b85506c0d41a0330620c01782e05a0881081f03c0700d0190260480800f)]
theorem table82_0 : correct roots z82.1 d82_0 k82_0 = true := by decide +kernel
theorem single82_0 : fast roots z82.1 z82.2 d82_0 k82_0 1 = true := by decide +kernel
def q82_0 := quick z82.1 z82.2 d82_0 k82_0 2
theorem step82_0_0 : (pairRows.take 40).all q82_0 = true := by decide +kernel
theorem step82_0_1 : ((pairRows.drop 40).take 40).all q82_0 = true := by decide +kernel
theorem step82_0_2 : (((pairRows.drop 40).drop 40).take 40).all q82_0 = true := by decide +kernel
theorem step82_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q82_0 = true := by decide +kernel
theorem double82_0 : fast roots z82.1 z82.2 d82_0 k82_0 2 = true := by
  change pairRows.all q82_0 = true
  apply joinRows 40 step82_0_0
  apply joinRows 40 step82_0_1
  apply joinRows 40 step82_0_2
  exact step82_0_3
theorem checked82_0 : check roots z82.1 z82.2 d82_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table82_0 single82_0 double82_0
theorem pass82 : certify roots z82.1 z82.2 d82_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked82_0,Bool.and_self]
  · decide +kernel
theorem ready82 : ready (base roots) (OddTwo.Small.colour z82.1) z82.2 := word lab tri pass82
def z83 : ℕ × Shade := ((recBits% 11 0x1d0750aa040a8130160230a612c211122042284103181244448888c014428449089110218428840c21802884a08c114140250340600a00f), 3)
def d83_0 : Data := ⟨![[(0, 5), (7, 2), (2, 7), (8, 4), (4, 8)], [(3, 8), (8, 2), (6, 1), (5, 0), (4, 7)], [(8, 7), (5, 5), (1, 0), (6, 8), (7, 1)], [(2, 8), (3, 7), (8, 1), (7, 6), (1, 2)]], ![[[20], [129], [20, 129]], [[48], [96], [9, 48]], [], [[10], [258], [10, 68]]]⟩
def k83_0 : Cache := ![(recBits% 11 0x343a8650ba1542683d065a6b49682ac556aa94c297528a25439e43c6788f016c2d45a4b41582ae554aa14929051ca30f31e43c4780cc196328648c81702d45a0ae15a2b0558aa1522a05307b0f41e43c0670c81702d85a0b015c2b03606a0d0198320620c01782204207c0e81c03404808810),(recBits% 11 0x68750da1942a84d08a0f415692d15a0ab155aaa552a614ba9652aa5144a8850ea19429e43c05b0b59692b055caa954292518a28f11e0330650c91702d85a8b415c2b0558aa14e2985287b0f41e4338660c81742e05b0b41602b8560aa0d81a8330620c0178220420800f81e03a0700d01902604808810),(recBits% 11 0xd0ea1b42e84d08a0f41969ad15a0aad552a852ea594aa94510a1d432853c8788f016c2d45a4b41582ac554aa14928c514798f21e0330658ca1902e05b8b61682b8568aa1522a05387c0f61e83c8780d019c330650c81782e85b0b41642c0570ac1541a8330640c41802f05c0b41102103c0700d81a03204c0800f),(recBits% 11 0x1a1742a84d08a0d4156a2d25a2b41562aa550a614b295512a1d432853c6788f09e02d85acb51682b0558aa94929051ca31451e83cc788f0198328640b816e2d85a8ad1582ac550a915029c5287c0f61e83c0670cc1942e85c0b61682c8570ac1541a8320600bc1682104007c0e81c03404808810)]
theorem table83_0 : correct roots z83.1 d83_0 k83_0 = true := by decide +kernel
theorem single83_0 : fast roots z83.1 z83.2 d83_0 k83_0 1 = true := by decide +kernel
def q83_0 := quick z83.1 z83.2 d83_0 k83_0 2
theorem step83_0_0 : (pairRows.take 40).all q83_0 = true := by decide +kernel
theorem step83_0_1 : ((pairRows.drop 40).take 40).all q83_0 = true := by decide +kernel
theorem step83_0_2 : (((pairRows.drop 40).drop 40).take 40).all q83_0 = true := by decide +kernel
theorem step83_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q83_0 = true := by decide +kernel
theorem double83_0 : fast roots z83.1 z83.2 d83_0 k83_0 2 = true := by
  change pairRows.all q83_0 = true
  apply joinRows 40 step83_0_0
  apply joinRows 40 step83_0_1
  apply joinRows 40 step83_0_2
  exact step83_0_3
theorem checked83_0 : check roots z83.1 z83.2 d83_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table83_0 single83_0 double83_0
theorem pass83 : certify roots z83.1 z83.2 d83_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked83_0,Bool.and_self]
  · decide +kernel
theorem ready83 : ready (base roots) (OddTwo.Small.colour z83.1) z83.2 := word lab tri pass83
def batch : Palette := [z80, z81, z82, z83]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready80
  · exact ready81
  · exact ready82
  · exact ready83
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B80

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B84
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z84 : ℕ × Shade := ((recBits% 11 0xe82d0350aa04328130118424248290111a1140c6048911122041c610a114022c430851081842804a0921142202a0520a0130240320600b015), 2)
def d84_0 : Data := ⟨![[(2, 5), (8, 0), (3, 1), (7, 3), (4, 8)], [(6, 4), (7, 5), (3, 6), (2, 8), (8, 3)], [(5, 5), (7, 0), (8, 8), (1, 4), (6, 6)], [(4, 0), (5, 1), (6, 3), (8, 7), (1, 5)]], ![[[20], [136], [36, 136]], [[136]], [[34], [34, 72]], []]⟩
def k84_0 : Cache := ![(recBits% 11 0x1a1d4368650aa1342282ad25a2b4154aa8530a594aa8950ea19429e43c6788f09e02d85acb41582ae558aa94828e518a28f31e43c4780cc1923205c0b716c2b4560ab1542a4540a714c2943d8790f019c3285d0b816c2d0570ac1541b0350660c81883005c0881001f03a0700d81a0260480880f),(recBits% 11 0x34368650ba1542283d06a0ab5169ad25a0ab15429852ca5144a8850e790f19e23c25b0b59692b0558aa94928e5187a0f31e43c4658c91902e05b0b51682b8560ab1542a4540a714c2943e07b0f21e0340660ca1902f05d0b61682c0570ac1541b0350660c81883005a0800f81e03a0680c8130240440800f),(recBits% 11 0x343a85d0aa13422835055a8b4d692d0558aad5429852ea594a28950ea14f19e23c25acb51682ae558aa954290518a28f41e43c4660cb1943245c0b716c2b8558a915029c5307c0f61e83c8780d019c330650c81702d85a0b21602b8560aa0d81a0330640c41802f05c0881001f03c0700d81a03204c0880f),(recBits% 11 0x343285d0aa1341e82ad45a4b45562ab554aa55429852ea594aa94512a2143a8650a790f19e02d85acb49582aa550a494828c5147a0f31e4330658c81702dc5b0ad1582a8548a714a1f03d87a0f21a0338660ba1702d8590b01581a0330640c01782e05a0840f81e03a0700d81a03204808810)]
theorem table84_0 : correct roots z84.1 d84_0 k84_0 = true := by decide +kernel
theorem single84_0 : fast roots z84.1 z84.2 d84_0 k84_0 1 = true := by decide +kernel
def q84_0 := quick z84.1 z84.2 d84_0 k84_0 2
theorem step84_0_0 : (pairRows.take 40).all q84_0 = true := by decide +kernel
theorem step84_0_1 : ((pairRows.drop 40).take 40).all q84_0 = true := by decide +kernel
theorem step84_0_2 : (((pairRows.drop 40).drop 40).take 40).all q84_0 = true := by decide +kernel
theorem step84_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q84_0 = true := by decide +kernel
theorem double84_0 : fast roots z84.1 z84.2 d84_0 k84_0 2 = true := by
  change pairRows.all q84_0 = true
  apply joinRows 40 step84_0_0
  apply joinRows 40 step84_0_1
  apply joinRows 40 step84_0_2
  exact step84_0_3
theorem checked84_0 : check roots z84.1 z84.2 d84_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table84_0 single84_0 double84_0
theorem pass84 : certify roots z84.1 z84.2 d84_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked84_0,Bool.and_self]
  · decide +kernel
theorem ready84 : ready (base roots) (OddTwo.Small.colour z84.1) z84.2 := word lab tri pass84
def z85 : ℕ × Shade := ((recBits% 11 0xe81a8350219c0a80d0160230a61090911221420608c0980242448820c21822804889010c1883086009011c1482804c0900d0190300540700d), 1)
def d85_0 : Data := ⟨![[(6, 8), (0, 3), (4, 5), (3, 4), (8, 0)], [(2, 6), (1, 2), (6, 0), (7, 8), (5, 5)], [(7, 7), (6, 6), (4, 2), (8, 5), (5, 8)], [(1, 8), (3, 0), (8, 6), (7, 3), (2, 5)]], ![[[9], [17], [17, 258]], [[34], [34, 136]], [[48], [96], [48, 257]], [[10], [136], [6, 136]]]⟩
def k85_0 : Cache := ![(recBits% 11 0x343285d0aa1141e82ad45a2b41562aa552aa14c29752ca554a28850ea14f21e33c4784b616a2d2560ab155292520a38f41e63c4780cc194324640b816e2d85a0ad1582ac550a914e2943e0790f019c328640bc1742d85a0b21601b0340640c4168220420800f81e03a0700d8190260480880f),(recBits% 11 0x1a1d4368650aa1342283d06a0ab51692d15a0ab1552a9530a594aa8950ca14f19e13c05b0b59682b055caa949290518a28f31e43c4658ca1923205b8b616a2b4550a814e2985287c0f61e83c8780d019c3285e0ba1702d0590ae1582a83606a0d01903005e0b8168220420800e81c03604c09011),(recBits% 11 0x343a8650ba1542683d065a8b4d68aac556aa94c29752ca5544a8850ea18f19e22d85acb41582ae558aa14929051ca28f31e032c650c91902dc5b0b51682b4560ab1542a0538a614a1f03d8790d019c328640bc1742d85a0b01582a83606a0d0198320620bc1702d0440841001f03a0700d0190260480880f),(recBits% 11 0x68750da1742684506a0ab51692d15a0ab15429652aa5144a8750a790f19e23c2780b616b2d45a0ab9562aa550a494828e518a28f41e63c4780cc196328640b616a2d0570ad1582a4540a714c2943e07b0f41e0338660c81782e85c0b61642c0570ac0d81a03005e0b41082003e0700d81a03204c09010)]
theorem table85_0 : correct roots z85.1 d85_0 k85_0 = true := by decide +kernel
theorem single85_0 : fast roots z85.1 z85.2 d85_0 k85_0 1 = true := by decide +kernel
def q85_0 := quick z85.1 z85.2 d85_0 k85_0 2
theorem step85_0_0 : (pairRows.take 40).all q85_0 = true := by decide +kernel
theorem step85_0_1 : ((pairRows.drop 40).take 40).all q85_0 = true := by decide +kernel
theorem step85_0_2 : (((pairRows.drop 40).drop 40).take 40).all q85_0 = true := by decide +kernel
theorem step85_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q85_0 = true := by decide +kernel
theorem double85_0 : fast roots z85.1 z85.2 d85_0 k85_0 2 = true := by
  change pairRows.all q85_0 = true
  apply joinRows 40 step85_0_0
  apply joinRows 40 step85_0_1
  apply joinRows 40 step85_0_2
  exact step85_0_3
theorem checked85_0 : check roots z85.1 z85.2 d85_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table85_0 single85_0 double85_0
theorem pass85 : certify roots z85.1 z85.2 d85_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked85_0,Bool.and_self]
  · decide +kernel
theorem ready85 : ready (base roots) (OddTwo.Small.colour z85.1) z85.2 := word lab tri pass85
def z86 : ℕ × Shade := ((recBits% 11 0x1d07506a043286102520a2042284103204304604c0122226414610c1142220428840c4184300500941202302a05209c0d01602a0380680c), 2)
def d86_0 : Data := ⟨![[(5, 5), (8, 7), (3, 0), (4, 8), (7, 4)], [(7, 6), (0, 1), (6, 5), (8, 4), (1, 8)], [(3, 3), (4, 0), (2, 7), (6, 1), (8, 6)], [(5, 4), (6, 6), (1, 3), (8, 1), (7, 7)]], ![[[24], [24, 129]], [[129], [6, 129]], [[20], [24], [10, 20]], [[34], [96]]]⟩
def k86_0 : Cache := ![(recBits% 11 0x1a1d4368650aa1342282ad25a2b4155aa9550a5d4b295528a2143a863c878cf116b2d25a0ac1562aa550a494828e518a28f41e43c4660cb1922e05b8b515c2b4560ab1522a0538a60f81e0340660ca1902f05c0b615c2b05506c0d4198320620b81682104007c0f01d03806c0d0190260480880f),(recBits% 11 0x343285d0aa1341e82ad45a6b4968aac556aa94c29752ca5544a883c878cf09e02d85a4b41572aa550a494828a3d0798f21e2330658ca1923205c0b716c2d45a0ad1582a8548a814e2943e07b0f41e43c0680ce1983205d0b61682c8570aa0d41a0330600bc1682003e0780e81c0360480880f),(recBits% 11 0x34368650ba1542283d055a8b4d692d0558aa954a9852ea5544a8850ea19429e43c2780b616a2d2560aa95429251ca31451e63c8780cc196328648b816e2d0570ac1562a8548a814e2983e07b0d01902f05d0b81682c8580ae1541a8340660c41802f05c0881081f03c0700d0190260480800f),(recBits% 11 0x1a1d42e85509a0f41a82ad35a4b45682aa552aa14ba95528a2143a8650a78cf116c2d65a8ac1572ac550a494828e5147a0f31e4330658ca1922e05b8b616a2b8558a91502983d87a0f21e0340660ca1902f05d0b61682c8580ae1581b0350640c41802f05c0b41102103e0740e01b0320480800f)]
theorem table86_0 : correct roots z86.1 d86_0 k86_0 = true := by decide +kernel
theorem single86_0 : fast roots z86.1 z86.2 d86_0 k86_0 1 = true := by decide +kernel
def q86_0 := quick z86.1 z86.2 d86_0 k86_0 2
theorem step86_0_0 : (pairRows.take 40).all q86_0 = true := by decide +kernel
theorem step86_0_1 : ((pairRows.drop 40).take 40).all q86_0 = true := by decide +kernel
theorem step86_0_2 : (((pairRows.drop 40).drop 40).take 40).all q86_0 = true := by decide +kernel
theorem step86_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q86_0 = true := by decide +kernel
theorem double86_0 : fast roots z86.1 z86.2 d86_0 k86_0 2 = true := by
  change pairRows.all q86_0 = true
  apply joinRows 40 step86_0_0
  apply joinRows 40 step86_0_1
  apply joinRows 40 step86_0_2
  exact step86_0_3
theorem checked86_0 : check roots z86.1 z86.2 d86_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table86_0 single86_0 double86_0
theorem pass86 : certify roots z86.1 z86.2 d86_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked86_0,Bool.and_self]
  · decide +kernel
theorem ready86 : ready (base roots) (OddTwo.Small.colour z86.1) z86.2 := word lab tri pass86
def z87 : ℕ × Shade := ((recBits% 11 0x1d05a06a154086502a04c08808c25212224408450820640a810c09802444849010718628049091120228440850c4184280490900941201b02c0500700d), 5)
def d87_0 : Data := ⟨![[(0, 4), (7, 8), (3, 2), (6, 1), (2, 6)], [(8, 8), (1, 4), (4, 2), (7, 1), (6, 6)], [(8, 3), (3, 8), (7, 0), (5, 4), (2, 2)], [(5, 0), (4, 7), (6, 4), (8, 2), (1, 1)]], ![[[65], [24, 65]], [[144], [65, 144]], [[132], [40, 132], [48, 132]], [[258], [68, 258], [96, 258]]]⟩
def k87_0 : Cache := ![(recBits% 11 0x68750da1942e85509a0f4196a2d35a4ab155aa852ea594a289510a1cf21e23c2780b61692d0558aa95429251c7a0f31e43c0660c91902dc5b0b51682b8568ac1562a8548a814c1ec3c8780cc1943205e0ba1702d85a0b21602b85606c0d4198320620c0170210400780e01b03404808810),(recBits% 11 0x1a1d43686509a0f4196a2d0558aa954aa8530a594aa94512a1d432853c6788f09e02d65a8b49682ae558aa95429051ca30f41e63c4660ca1923205c0b716c2d45a0ae15a2b0550a91502985287b0f21e0340650c81782e85a0b21602b05506c0d41a0320620c01782e05a0881082003a0700d81a0320480880f),(recBits% 11 0x1a1d4368650ba1342283d065a8b45682ac556aa14ba95512a21432853c8788f096c2d65a8b41572aa550a494828e5147a0f21e0330650c816c2d45a0ae1582ac550a714c2943e07b0f41e0338660ca1902f05d0b816c2c8580ac1541b0350640c41802f0420800f01c0360680c8130240440800f),(recBits% 11 0x1a1942a83d06a0ab5169ad0558aad552a9550a614ba9652aa5144a8850ea14f21e33c25b0b59682b055caa949290518a28f41e63c8658ca1922e05b8b615a2b0558a914e2983e07b0f41e0338660c81742e05a0b21602b8350680cc1883005e0b81682104007c0f01d03806c0d0190240440800f)]
theorem table87_0 : correct roots z87.1 d87_0 k87_0 = true := by decide +kernel
theorem single87_0 : fast roots z87.1 z87.2 d87_0 k87_0 1 = true := by decide +kernel
def q87_0 := quick z87.1 z87.2 d87_0 k87_0 2
theorem step87_0_0 : (pairRows.take 40).all q87_0 = true := by decide +kernel
theorem step87_0_1 : ((pairRows.drop 40).take 40).all q87_0 = true := by decide +kernel
theorem step87_0_2 : (((pairRows.drop 40).drop 40).take 40).all q87_0 = true := by decide +kernel
theorem step87_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q87_0 = true := by decide +kernel
theorem double87_0 : fast roots z87.1 z87.2 d87_0 k87_0 2 = true := by
  change pairRows.all q87_0 = true
  apply joinRows 40 step87_0_0
  apply joinRows 40 step87_0_1
  apply joinRows 40 step87_0_2
  exact step87_0_3
theorem checked87_0 : check roots z87.1 z87.2 d87_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table87_0 single87_0 double87_0
theorem pass87 : certify roots z87.1 z87.2 d87_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked87_0,Bool.and_self]
  · decide +kernel
theorem ready87 : ready (base roots) (OddTwo.Small.colour z87.1) z87.2 := word lab tri pass87
def batch : Palette := [z84, z85, z86, z87]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready84
  · exact ready85
  · exact ready86
  · exact ready87
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B84

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B88
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z88 : ℕ × Shade := ((recBits% 11 0x1d05a02a04318150260430a6129090820640a810c118130048890111220414608a3114218428620c2180298450880a4140240340600b00f), 0)
def d88_0 : Data := ⟨![[(7, 3), (3, 4), (4, 5), (8, 6), (1, 1)], [(2, 7), (5, 3), (4, 6), (7, 2), (8, 8)], [(8, 4), (2, 6), (6, 8), (1, 2), (5, 1)], [(0, 5), (7, 8), (8, 3), (6, 4), (3, 6)]], ![[[10], [144], [144, 258]], [[20], [48], [48, 258]], [[34], [20, 34], [34, 68]], [[72]]]⟩
def k88_0 : Cache := ![(recBits% 11 0xd0ca1742a84d07a0d4156a2d3558aad5529752ca5544a8850ea18f21e33c4784f016c2d65a0ac1572ac554a494828e518a28f41e63c4780cc196328640b816e2d85a8b415a2b0550a914e2985287c0f61e0340670ca1902e85b0b41642c05606a0d01802f05a0840f81e03a0700d8190240440800f),(recBits% 11 0x34368650ba1141e835055a8b45682ac554aa55429852ca5544a8750c790f19e22d85acb51692d0560ab95629251ca31451e83c0658ca1902e05b8b615c2b4560aa1522a05287c0f61e4338650bc1742d85a0b21602a83606a0d0190310600bc1702d0440841001f03a0700d81a0240440800f),(recBits% 11 0xd0ea1942e84d08a0f4196a2d35a4b45562ab554aa55429752ca5144a8850ea19429e33c2780b616b2d25a0ac1572a8524a31451e43c4780cb1923205b8b61682b0558a814e2943e07b0f41e43c0680ce1902f05c0b61682c8580ae1582a8360680cc1903005e0b8168220400780e81c03604c0800f),(recBits% 11 0x1a1d43685d0aa13422832d45a4b4155aaa550a614ba96528a25442873c8788f09e02d45a4ac1552a8524a39461e83cc790f11e032c650c81702dc5b0b51682b8560ab1542a0538a60f61e83c8780d019c330640bc1742e05b0b41642c05606a0cc1903005e0b81102104007c0e81b03404c09011)]
theorem table88_0 : correct roots z88.1 d88_0 k88_0 = true := by decide +kernel
theorem single88_0 : fast roots z88.1 z88.2 d88_0 k88_0 1 = true := by decide +kernel
def q88_0 := quick z88.1 z88.2 d88_0 k88_0 2
theorem step88_0_0 : (pairRows.take 40).all q88_0 = true := by decide +kernel
theorem step88_0_1 : ((pairRows.drop 40).take 40).all q88_0 = true := by decide +kernel
theorem step88_0_2 : (((pairRows.drop 40).drop 40).take 40).all q88_0 = true := by decide +kernel
theorem step88_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q88_0 = true := by decide +kernel
theorem double88_0 : fast roots z88.1 z88.2 d88_0 k88_0 2 = true := by
  change pairRows.all q88_0 = true
  apply joinRows 40 step88_0_0
  apply joinRows 40 step88_0_1
  apply joinRows 40 step88_0_2
  exact step88_0_3
theorem checked88_0 : check roots z88.1 z88.2 d88_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table88_0 single88_0 double88_0
theorem pass88 : certify roots z88.1 z88.2 d88_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked88_0,Bool.and_self]
  · decide +kernel
theorem ready88 : ready (base roots) (OddTwo.Small.colour z88.1) z88.2 := word lab tri pass88
def z89 : ℕ × Shade := ((recBits% 11 0x1d0750aa0c32812c2120a404448851021140c814c098022444488106208304510a0114224420630a4140230290500940d8150280380680c), 0)
def d89_0 : Data := ⟨![[(8, 3), (6, 8), (5, 4), (3, 6), (2, 1)], [(6, 4), (7, 5), (0, 8), (5, 7), (8, 1)], [(4, 7), (2, 6), (8, 5), (1, 4), (3, 1)], [(7, 4), (4, 1), (1, 5), (8, 7), (6, 2)]], ![[[96]], [[33], [65]], [[20], [10, 20]], [[258], [17, 258], [144, 258]]]⟩
def k89_0 : Cache := ![(recBits% 11 0x68750da1942e84d08a0f4196a2d35a4b45562aa552aa14ba9652aa5144a8750ca14f21e32d85a8b41572ac550a494828e5147a0f31e23c0660c91902dc5a8b415c2ac550a814c2943e07a0f019c330650c81782e85c0b61682c8580ac1541b0340660c41782e05a0841001e03806c0d0130240440800f),(recBits% 11 0x686d0ca1742a84506a0ab5169ad25a0ab1552a8530a5d4b294512a21429e43c4784b616b2d45a4ac1562aa524a40f41e43c4780cc1943205c0b616a2d0570ac1562a8530a50f81ec3c8780d019c330640bc1742e05b0b41642c05606c0d41a0330640c41802e05a0881081f03c0740e01a03204c0800f),(recBits% 11 0x1a1d42e85509a1141a82ad45a6b4968aab554aa54c29752ca5144a8850ea14f21e33c4784f016b2d45a4b41582ae558a494828c5147a0f31e43c4658c91902e05b8b61682b8560aa15029c530a50f61e83c8680ce1782e05b0b215c2b0340660c81802f05c0b41102003c0740e01b03204c08810),(recBits% 11 0x685d0aa1341e835055a8b4d692ac554aa54ba9652aa254428750c78cf11e13c05acb51692d0558aa954290518a28f31e43c0660cb1923205c0b716c2d45a0ae15a2ac550a915029c5287c0f61e83c0680ce1902f05d0b41642c05706c0d4198320600bc1702d0440840f81e03a0700d81a03204c0800f)]
theorem table89_0 : correct roots z89.1 d89_0 k89_0 = true := by decide +kernel
theorem single89_0 : fast roots z89.1 z89.2 d89_0 k89_0 1 = true := by decide +kernel
def q89_0 := quick z89.1 z89.2 d89_0 k89_0 2
theorem step89_0_0 : (pairRows.take 40).all q89_0 = true := by decide +kernel
theorem step89_0_1 : ((pairRows.drop 40).take 40).all q89_0 = true := by decide +kernel
theorem step89_0_2 : (((pairRows.drop 40).drop 40).take 40).all q89_0 = true := by decide +kernel
theorem step89_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q89_0 = true := by decide +kernel
theorem double89_0 : fast roots z89.1 z89.2 d89_0 k89_0 2 = true := by
  change pairRows.all q89_0 = true
  apply joinRows 40 step89_0_0
  apply joinRows 40 step89_0_1
  apply joinRows 40 step89_0_2
  exact step89_0_3
theorem checked89_0 : check roots z89.1 z89.2 d89_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table89_0 single89_0 double89_0
theorem pass89 : certify roots z89.1 z89.2 d89_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked89_0,Bool.and_self]
  · decide +kernel
theorem ready89 : ready (base roots) (OddTwo.Small.colour z89.1) z89.2 := word lab tri pass89
def z90 : ℕ × Shade := ((recBits% 11 0x3a0b40542a8350219c05808c292124142284102982302480888a1140240448860c21482804909011c1502804c0940d01902c0540a00c), 0)
def d90_0 : Data := ⟨![[(7, 8), (3, 4), (0, 5), (5, 7), (8, 1)], [(1, 7), (8, 2), (6, 3), (5, 8), (2, 4)], [(4, 1), (1, 8), (8, 4), (6, 5), (7, 7)], [(3, 7), (6, 8), (8, 6), (7, 1), (4, 4)]], ![[[33]], [[34], [68], [34, 132]], [], [[72], [144], [72, 144]]]⟩
def k90_0 : Cache := ![(recBits% 11 0x686d0ca1742a84506a0ab5169ad25a2ab155aaa530a5d4b295512a21431e43c4784f016b2d45a0ac1572ac554aa149290518a28f41e43c4780cc1943205b0b51682b8560ab1542a45287c0f61e83c0680ce1943205e0ba1702d85a0b21602b03606a0c81883005a0881082003e0780e81a0320480800f),(recBits% 11 0xd0ea1b43284d08a0ab5169ad25a2b41562ab554aa55429752aa5144a8850ea14f21e13c05b0b59692d055caa149290518a28f41e43c4780cc1923205b0b51682b8560a714c2943e07b0f41e0338660ca1902f05d0b61642b8560aa0d81a8340660c41802f05c0b41082003e0700d81a02604808810),(recBits% 11 0x68750da1542684506a0ab4d692d1556aa954aa852ea594aa94510a1d432853c8788f09e02d85a8b49582ac554aa14928e518a28f41e63c8788cc196328648c81702dc5b0b515c2b4560aa1522a0530a50f81ec3d0790d01983285e0ba1702c8580ae0d81a0320620c01782e05a0881082003c0700d81a03204c09011),(recBits% 11 0x1a1d43685d0aa13422835055a2b41562aa552a614b295528a2543a8650a790f19e02d85a8ac1572ac550a494828e514798f21e23c0660cb1943245c0b616a2d0570ad1582ac550a814e2985287b0f41e4338660ca1902e85c0b61682c0570aa0d81a8340660c41802e0440840f81e03a0700d81a0260440800f)]
theorem table90_0 : correct roots z90.1 d90_0 k90_0 = true := by decide +kernel
theorem single90_0 : fast roots z90.1 z90.2 d90_0 k90_0 1 = true := by decide +kernel
def q90_0 := quick z90.1 z90.2 d90_0 k90_0 2
theorem step90_0_0 : (pairRows.take 40).all q90_0 = true := by decide +kernel
theorem step90_0_1 : ((pairRows.drop 40).take 40).all q90_0 = true := by decide +kernel
theorem step90_0_2 : (((pairRows.drop 40).drop 40).take 40).all q90_0 = true := by decide +kernel
theorem step90_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q90_0 = true := by decide +kernel
theorem double90_0 : fast roots z90.1 z90.2 d90_0 k90_0 2 = true := by
  change pairRows.all q90_0 = true
  apply joinRows 40 step90_0_0
  apply joinRows 40 step90_0_1
  apply joinRows 40 step90_0_2
  exact step90_0_3
theorem checked90_0 : check roots z90.1 z90.2 d90_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table90_0 single90_0 double90_0
theorem pass90 : certify roots z90.1 z90.2 d90_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked90_0,Bool.and_self]
  · decide +kernel
theorem ready90 : ready (base roots) (OddTwo.Small.colour z90.1) z90.2 := word lab tri pass90
def z91 : ℕ × Shade := ((recBits% 11 0xe82d03a02a140880b01184b0848088d0921140a608c012122041c618a2142244420620c2180288500921182282a04c0900d01802c0380680c), 1)
def d91_0 : Data := ⟨![[(7, 0), (8, 8), (5, 4), (1, 6), (2, 7)], [(4, 0), (6, 7), (7, 5), (8, 2), (5, 3)], [(8, 6), (3, 3), (6, 0), (4, 5), (2, 8)], [(6, 6), (7, 4), (1, 8), (8, 5), (0, 0)]], ![[[34], [132], [48, 132]], [[96], [18, 96]], [[20]], [[65]]]⟩
def k91_0 : Cache := ![(recBits% 11 0xd0ea1942a84d08a0f4156a2d35a4b45562ab554a594aa89510a1d431e43c6784f016c2d65a8b49682ae558aa954292520a39451e83cc780cc1923205b8b51682b8558a91502985287b0f41e43c0670cc1943205e0b816c2d0590ae1582a8360660c81883005e0b81682003e0780e01a0320440800f),(recBits% 11 0x68750ca1742a83d06a0ab5169ad1558aad54aa8530a5d4aa94512a19429e33c05b0b51682b055cab154292520a39451e63c8788cb194324640b616a2d0568ac1562a0538a614a1f03d87a0ce1983285e0b816c2c8580ae1581b0350680cc190310600b81682204207c0f01d03806c0d0190260480880f),(recBits% 11 0x1a1d4368650ba1342283ad45a4b45682ab554aa14ba9652aa254428750ca14f21e13c05b0b59682ae554aa14828c514790f11e0330658ca16e2d85a8b415c2b4558aa1522a0538a614a1f03d0780cc1902f05c0b61682c8570ac0d81a8340640c41782d04007c0f01c0360680c8130240440800f),(recBits% 11 0x1a1d42e85507a0d4156a2d35a4b41562ab550a614ba96510a1d429e43c4784b616b2d45a4ac1572ac554a41461e83cc788f019832c650c91702dc5b0b51682b4558aa15029c530a50f81ec3d0790f01a0338660ca1902f05d0b61682c0570ac0d81a83205e0b81682203e0780e01b0320480800f)]
theorem table91_0 : correct roots z91.1 d91_0 k91_0 = true := by decide +kernel
theorem single91_0 : fast roots z91.1 z91.2 d91_0 k91_0 1 = true := by decide +kernel
def q91_0 := quick z91.1 z91.2 d91_0 k91_0 2
theorem step91_0_0 : (pairRows.take 40).all q91_0 = true := by decide +kernel
theorem step91_0_1 : ((pairRows.drop 40).take 40).all q91_0 = true := by decide +kernel
theorem step91_0_2 : (((pairRows.drop 40).drop 40).take 40).all q91_0 = true := by decide +kernel
theorem step91_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q91_0 = true := by decide +kernel
theorem double91_0 : fast roots z91.1 z91.2 d91_0 k91_0 2 = true := by
  change pairRows.all q91_0 = true
  apply joinRows 40 step91_0_0
  apply joinRows 40 step91_0_1
  apply joinRows 40 step91_0_2
  exact step91_0_3
theorem checked91_0 : check roots z91.1 z91.2 d91_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table91_0 single91_0 double91_0
theorem pass91 : certify roots z91.1 z91.2 d91_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked91_0,Bool.and_self]
  · decide +kernel
theorem ready91 : ready (base roots) (OddTwo.Small.colour z91.1) z91.2 := word lab tri pass91
def batch : Palette := [z88, z89, z90, z91]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready88
  · exact ready89
  · exact ready90
  · exact ready91
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B88

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B92
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z92 : ℕ × Shade := ((recBits% 11 0xe81a870ca1840a8130218530948290111206408608c01212244448810520830848890110218428840c41843005008c1141482804806c0b00d), 0)
def d92_0 : Data := ⟨![[(3, 6), (0, 8), (6, 4), (8, 1), (7, 7)], [(5, 6), (8, 3), (2, 2), (4, 5), (3, 8)], [(4, 2), (7, 1), (5, 8), (8, 6), (1, 4)], [(8, 4), (7, 8), (2, 6), (6, 1), (1, 5)]], ![[[9], [136], [9, 68]], [[36], [24, 36]], [[34], [48], [17, 34]], [[6]]]⟩
def k92_0 : Cache := ![(recBits% 11 0x1a1942e85509a0f41569ad25a2b4155aa952ea594aa94510a1d429e43c6784f016c2d65a4ab9552a8524a41451e83cc788f019832c650c91702dc5b0b51682b8560ab1542a0538a50f61e83c8680cc1943205e0ba1702d85a0b21602b83606a0d01983105e0881082003c0740e0190260480880f),(recBits% 11 0x1a1d4368650aa1342283d055a8b49682ab554aa55429852ea554a28950ea19429e43c4784b59692d0560ab9552a8524a414728a3d0790f1196328648b816e2b8568ac1562a4540a714c1e83c8780d01943205e0b816c2d0590ae1581a8340640c01782e05a0840f81e03a0700d0190260480800f),(recBits% 11 0x68650ba1542683d06a0ab5169ad2556aa95429852ea594a289510a1d429e43c6784f016c2d65a8b49582ae558aa954292520a394628a3cc788cc196324640b816e2d45a0ad1542a4540a614a1f03d87a0f21a0338660ba1702d8590ae1581a8340660c81883005e0b41081f03c0700d81a03204808810),(recBits% 11 0x1a1b43285d09a1141e832d45a6b49682ac556aa94c297528a2143a853c4784f016c2d45a4b41582aa550a494728c5147a0f31e43c4660cb194324640b816e2d45a0ac1562a8548a814e2985287c0f61e83c8780d01943205d0b816c2d0590b01582a8350680cc1903105e0b81682103c0740e01a0240440800f)]
theorem table92_0 : correct roots z92.1 d92_0 k92_0 = true := by decide +kernel
theorem single92_0 : fast roots z92.1 z92.2 d92_0 k92_0 1 = true := by decide +kernel
def q92_0 := quick z92.1 z92.2 d92_0 k92_0 2
theorem step92_0_0 : (pairRows.take 40).all q92_0 = true := by decide +kernel
theorem step92_0_1 : ((pairRows.drop 40).take 40).all q92_0 = true := by decide +kernel
theorem step92_0_2 : (((pairRows.drop 40).drop 40).take 40).all q92_0 = true := by decide +kernel
theorem step92_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q92_0 = true := by decide +kernel
theorem double92_0 : fast roots z92.1 z92.2 d92_0 k92_0 2 = true := by
  change pairRows.all q92_0 = true
  apply joinRows 40 step92_0_0
  apply joinRows 40 step92_0_1
  apply joinRows 40 step92_0_2
  exact step92_0_3
theorem checked92_0 : check roots z92.1 z92.2 d92_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table92_0 single92_0 double92_0
theorem pass92 : certify roots z92.1 z92.2 d92_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked92_0,Bool.and_self]
  · decide +kernel
theorem ready92 : ready (base roots) (OddTwo.Small.colour z92.1) z92.2 := word lab tri pass92
def z93 : ℕ × Shade := ((recBits% 11 0xe82d03a02a1c31861015852224428450398230248483105208308600a3124224440840c01482884908c0a81401802c0500700d), 0)
def d93_0 : Data := ⟨![[(6, 1), (7, 3), (2, 7), (8, 6), (1, 8)], [(6, 5), (1, 7), (0, 3), (7, 1), (8, 4)], [(7, 5), (6, 3), (4, 7), (3, 4), (8, 1)], [(8, 5), (5, 2), (4, 3), (2, 8), (3, 7)]], ![[[6], [6, 136]], [[65]], [[24]], [[40], [48]]]⟩
def k93_0 : Cache := ![(recBits% 11 0x343285d0aa1341e835055a8b4d692d0558aa95429852ea514428750a790f11e12d85acb51692b055caa9492905187a0f31e43c4780cb194324640b816e2d45a0ad1582a8548a814e2983e07b0f41e4340650c81742e05b0b41642c0570ac1541a8340660c81883005e0b81682103e0740e01a0320440800f),(recBits% 11 0x686d0ca15422835055a8b4968ad0558aa954aa8530a594aa94512a19429e43c6788f096c2d65a8b49582ae558aa9492903d0798f21e2330658ca1923205b8b616a2d0570ad1542a4530a50f81e83c8780d019c330650c81782e85c0b41602b05506c0d41a0310600b8168220400780e81c03404c0900f),(recBits% 11 0x1a1b43285d0aa1141e835055a8b4d68aac554aa54c29752ca5544a8850ea18f21e33c4780b616a2d0560ab9562a8524a41451e83cc788cc194324640b816c2d45a0ae15a2b0550a814e298528790f01a0338650c81782e85b0b41642b05506c0d01983105e0b81682104007c0f01d03806c0d0130240440800f),(recBits% 11 0x343a86d0ca17426845075a8b4d68ad0556aa954aa8530a594a28950ea19429e43c6788f016b2d45a0ac1562aa550a414728c5147a0f31943205c0b61682b8568aa1522a0538a50f61e43c0680ca1902f05d0b41642c0560aa0d41a0330600bc1702d0440800f81e03a06c0d0130240440800f)]
theorem table93_0 : correct roots z93.1 d93_0 k93_0 = true := by decide +kernel
theorem single93_0 : fast roots z93.1 z93.2 d93_0 k93_0 1 = true := by decide +kernel
def q93_0 := quick z93.1 z93.2 d93_0 k93_0 2
theorem step93_0_0 : (pairRows.take 40).all q93_0 = true := by decide +kernel
theorem step93_0_1 : ((pairRows.drop 40).take 40).all q93_0 = true := by decide +kernel
theorem step93_0_2 : (((pairRows.drop 40).drop 40).take 40).all q93_0 = true := by decide +kernel
theorem step93_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q93_0 = true := by decide +kernel
theorem double93_0 : fast roots z93.1 z93.2 d93_0 k93_0 2 = true := by
  change pairRows.all q93_0 = true
  apply joinRows 40 step93_0_0
  apply joinRows 40 step93_0_1
  apply joinRows 40 step93_0_2
  exact step93_0_3
theorem checked93_0 : check roots z93.1 z93.2 d93_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table93_0 single93_0 double93_0
theorem pass93 : certify roots z93.1 z93.2 d93_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked93_0,Bool.and_self]
  · decide +kernel
theorem ready93 : ready (base roots) (OddTwo.Small.colour z93.1) z93.2 := word lab tri pass93
def z94 : ℕ × Shade := ((recBits% 11 0x3a0ea15408650c61840880ac2984a42442840c0913208304600a214024845089110218428600a2118228440520a01381a0300540a00e), 1)
def d94_0 : Data := ⟨![[(5, 0), (8, 4), (6, 3), (2, 6), (4, 8)], [(7, 7), (6, 4), (8, 6), (0, 5), (2, 0)], [(1, 2), (3, 6), (7, 3), (8, 0), (6, 7)], [(8, 3), (1, 8), (4, 6), (7, 5), (3, 4)]], ![[[36], [48], [68]], [[129]], [[10], [72], [136]], [[10], [144], [10, 144]]]⟩
def k94_0 : Cache := ![(recBits% 11 0x1a1d4368650aa1342283d055a6b49682ac556aa954aa8530a594aa94512a2143a863c878cf096c2d65a4aa954292520a31451e63c4660cb1943245c0b615c2b4560ab15229c5307b0f41e43c0660ca1902e85c0b61602b8560aa0d81a8330640c01782e05a0881001f03c0740d0190260480880f),(recBits% 11 0xd0ea1b42e85509a0d4156a2d35a4ab155aaa552a5d4b29550ea18f21e33c4780b596a2d055cab15429251ca28f41e63c8788f0198328648c816e2d85a0ae15a2b0558a914c2943e07b0f41e43c0670cc1943205d0b816c2d0590ae1581b0350680cc1903105e0b81682003e0780d81a03204c0880f),(recBits% 11 0xd0ea1942e84d07a0cb5169ad15a0ab155a9852ea554a28950ca14f19e23c25a8b41572ac554aa14828e518a28f41e63c4780cc196328640b816e2d85a8b415a2b0558a915029c5287c0f61e83c0680ce1983285e0b816c2c0570ac1541b0350620c01782d0440841001f03a0700d01902604808810),(recBits% 11 0xd0ea1b43284d08a0f41968ad0554aa55429852ca554a28950ea19429e43c6788f09e02d65a8b49682b055cab154292520a394628a3d0798f1194324640b716c2d45a0ae15a2b0550a91502985287b0f21e0340670ca1902f05d0b41642c0560aa0d41a03005e0b41102003c0740e01b0340480880f)]
theorem table94_0 : correct roots z94.1 d94_0 k94_0 = true := by decide +kernel
theorem single94_0 : fast roots z94.1 z94.2 d94_0 k94_0 1 = true := by decide +kernel
def q94_0 := quick z94.1 z94.2 d94_0 k94_0 2
theorem step94_0_0 : (pairRows.take 40).all q94_0 = true := by decide +kernel
theorem step94_0_1 : ((pairRows.drop 40).take 40).all q94_0 = true := by decide +kernel
theorem step94_0_2 : (((pairRows.drop 40).drop 40).take 40).all q94_0 = true := by decide +kernel
theorem step94_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q94_0 = true := by decide +kernel
theorem double94_0 : fast roots z94.1 z94.2 d94_0 k94_0 2 = true := by
  change pairRows.all q94_0 = true
  apply joinRows 40 step94_0_0
  apply joinRows 40 step94_0_1
  apply joinRows 40 step94_0_2
  exact step94_0_3
theorem checked94_0 : check roots z94.1 z94.2 d94_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table94_0 single94_0 double94_0
theorem pass94 : certify roots z94.1 z94.2 d94_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked94_0,Bool.and_self]
  · decide +kernel
theorem ready94 : ready (base roots) (OddTwo.Small.colour z94.1) z94.2 := word lab tri pass94
def z95 : ℕ × Shade := ((recBits% 11 0x1d03a02a143286102603b0b48490511221440844c11802424448810620a410608a3124220430850c01282484808c1101301a0320500680c), 2)
def d95_0 : Data := ⟨![[(2, 7), (8, 6), (4, 8), (1, 5), (6, 1)], [(2, 8), (7, 4), (8, 1), (6, 0), (3, 3)], [(3, 6), (5, 7), (7, 1), (8, 0), (1, 4)], [(6, 6), (4, 3), (5, 0), (7, 5), (8, 7)]], ![[[6], [18], [6, 24]], [[68]], [[10], [34], [136]], [[96], [144], [18, 96]]]⟩
def k95_0 : Cache := ![(recBits% 11 0x343a8650aa1342282ad45a6b41562ab554aa54c29752ca5544a8850ea19429e23c2780b596a2d25a0ab9562aa520a39461e83cc788f019832c648c81702dc5b0b51582ac550a915029c5287b0f21e0340670ca1782d8590ac1541b0340660c81883005e0b8168220400700d81a0260440800f),(recBits% 11 0x68750da1742a84d08a0cb5169ad25a0aad552a8530a5d4b28950ea14f21e23c2780b51692d0558aa94928e518a28f41e63c8788f0196328648b816e2d8570ad1562a8548a814e2985287b0f21e0340660ca1782e85c0b61682c8580ae1582a8340660c81802f05a0881082003e0740e01a0240440800f),(recBits% 11 0x68650ba1542683d06a0ab5169ad1558aad4c29752aa5144a8650a790f19e23c05b0b596a2d2560ab9562aa550a494828e5147a0f31e43c0660cb1942dc5b0b415a2a8548a814e1f03d8790d0198328640ba1702d0590b015c2b0550680cc1802f05c0841001f03a0700d0190240440800f),(recBits% 11 0xd0da1942e85508a0f41a82ad45a4aa954aa8530a594aa94512a19429e43c25b0b596a2d2560ab95629051ca30f41e63c0660cb1923205c0b716a2d0570ad1562a8548a814c1f03d87a0f01a0338640ba1702d0590ae1541b0350660c81883005e0b8168220420800f81d03806c0d0190260480880f)]
theorem table95_0 : correct roots z95.1 d95_0 k95_0 = true := by decide +kernel
theorem single95_0 : fast roots z95.1 z95.2 d95_0 k95_0 1 = true := by decide +kernel
def q95_0 := quick z95.1 z95.2 d95_0 k95_0 2
theorem step95_0_0 : (pairRows.take 40).all q95_0 = true := by decide +kernel
theorem step95_0_1 : ((pairRows.drop 40).take 40).all q95_0 = true := by decide +kernel
theorem step95_0_2 : (((pairRows.drop 40).drop 40).take 40).all q95_0 = true := by decide +kernel
theorem step95_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q95_0 = true := by decide +kernel
theorem double95_0 : fast roots z95.1 z95.2 d95_0 k95_0 2 = true := by
  change pairRows.all q95_0 = true
  apply joinRows 40 step95_0_0
  apply joinRows 40 step95_0_1
  apply joinRows 40 step95_0_2
  exact step95_0_3
theorem checked95_0 : check roots z95.1 z95.2 d95_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table95_0 single95_0 double95_0
theorem pass95 : certify roots z95.1 z95.2 d95_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked95_0,Bool.and_self]
  · decide +kernel
theorem ready95 : ready (base roots) (OddTwo.Small.colour z95.1) z95.2 := word lab tri pass95
def batch : Palette := [z92, z93, z94, z95]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready92
  · exact ready93
  · exact ready94
  · exact ready95
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B92
