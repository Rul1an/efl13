module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B48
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

def z48 : ℕ × Shade := ((recBits% 11 0x3a074054186102d8530948490109a043064888290414428450092120220430850c21802904a0921202382a0500940c81802c0540a00e), 3)
def d48_0 : Data := ⟨![[(2, 2), (3, 8), (7, 7), (5, 4), (8, 6)], [(1, 0), (7, 2), (8, 7), (3, 6), (6, 1)], [(7, 4), (1, 2), (6, 5), (4, 1), (2, 6)], [(4, 6), (8, 4), (6, 7), (0, 5), (5, 2)]], ![[[40], [132], [33, 132]], [[136]], [[20], [144], [10, 20]], [[33], [33, 72]]]⟩
def k48_0 : Cache := ![(recBits% 11 0x1a1b43285508a0f41a82ad45a6b45682ac556aa14c297512a21432853c8788f016c2d45a0ac1572ac554a494828e518a28f41e43c4780cc1902e05b0b515c2b0558aa14e2985287c0f61e83c0680cc1942f05d0b61682c8580ae1541b0350680c81883005e0881082003e0740e01a0260440800f),(recBits% 11 0x343a86d0ba13422832d45a6b49682ac554a614ba96528a2143a853c6788f09e02d45a4b41572ac554a414728c5147a0f31e43c4660c91902e05b8b616a2d0568ac1562a4538a614a1f03d0790f01a0338660ca1902f05d0b61642c0570ac1541b0340660c41782d0440841001f03a0700d01902604808810),(recBits% 11 0x1a1d4368650aa1342283d06a0ab5168aac556aa954a9752ca5544a8750c790f19e13c05b0b59692ae554aa149290518a28f41e43c4780cc196328648c816e2d45a0ae1582a8540a714c2943e07a0f21e0330650bc1702d0590ae1582a83606a0c81883005e0b41082003c0700d81a03204c09011),(recBits% 11 0x343a86d0ca1542683d055a8b4968aac556aa954aa8530a5d4b295528a2543a8650a78cf09e02d85acb41582ae554aa14928c514798f21e232c648c816c2d45a0ad1582ac550a714c1f03d87a0f21a0338660bc1742d8590ae1581b0340660c81782e05a0881082003e0780e81a03204c0880f)]
theorem table48_0 : correct roots z48.1 d48_0 k48_0 = true := by decide +kernel
theorem single48_0 : fast roots z48.1 z48.2 d48_0 k48_0 1 = true := by decide +kernel
def q48_0 := quick z48.1 z48.2 d48_0 k48_0 2
theorem step48_0_0 : (pairRows.take 40).all q48_0 = true := by decide +kernel
theorem step48_0_1 : ((pairRows.drop 40).take 40).all q48_0 = true := by decide +kernel
theorem step48_0_2 : (((pairRows.drop 40).drop 40).take 40).all q48_0 = true := by decide +kernel
theorem step48_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q48_0 = true := by decide +kernel
theorem double48_0 : fast roots z48.1 z48.2 d48_0 k48_0 2 = true := by
  change pairRows.all q48_0 = true
  apply joinRows 40 step48_0_0
  apply joinRows 40 step48_0_1
  apply joinRows 40 step48_0_2
  exact step48_0_3
theorem checked48_0 : check roots z48.1 z48.2 d48_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table48_0 single48_0 double48_0
theorem pass48 : certify roots z48.1 z48.2 d48_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked48_0,Bool.and_self]
  · decide +kernel
theorem ready48 : ready (base roots) (OddTwo.Small.colour z48.1) z48.2 := word lab tri pass48
def z49 : ℕ × Shade := ((recBits% 11 0xe82d03a021940981101a0230a61090d112214208150218224248089111220418828c118028049090112184290510941182284404e06c0a80c), 3)
def d49_0 : Data := ⟨![[(4, 1), (6, 2), (7, 0), (8, 6), (5, 8)], [(6, 8), (3, 7), (7, 2), (0, 4), (8, 1)], [(1, 7), (3, 5), (5, 6), (6, 1), (8, 8)], [(8, 2), (4, 5), (1, 6), (2, 0), (7, 4)]], ![[[144], [65, 144]], [[9], [9, 132]], [[40], [6, 40]], [[18], [20], [5, 18]]]⟩
def k49_0 : Cache := ![(recBits% 11 0x1a1d43285d0aa1341e835055a6b45562a9550a614ba95512a21432853c6788f016c2d65a8b41582ae558aa14928e514798f21e232c650c916e2d85a8b415a2b0550a814c2943e07b0f41a0330650bc1742e05b0b21602b85606c0d4198320600bc1702d0420800f81e03a0700d81902604808810),(recBits% 11 0x34368650ba1541e835055a8b4d68aac556aa14ba95528a25432853c8788f096c2d65a8ac1572ac524a39461e83cc790f11e032c650c81702dc5b0b51682b8568ab1542a4538a614a1f03d8780d019c330650c81782e05b0b41642b85506c0d41a0320620bc1102104007c0e81a0320440800f),(recBits% 11 0x34368650ba1141e82ad35a4b45682ac556aa14c29652aa5144a8850ea19429e43c2780b616a2d0560ab155292518a28f41e63c4780cc1902e05b8b415c2b4558a91502985287c0f61e83c0680ce1943205e0ba1702d8590b015c2b03606a0d01802f05a0841001f03a0700d81a03204c08810),(recBits% 11 0x1a1d43685d09a1141d69ad25a0aad54aa852ca554a28850ea19429e33c4784f016c2d65a8b49682b0558aa954292520a31451e83cc790f019832c650c91902e05b0b415c2b4558a914e2985287c0f61e8340640ba1682c8580ae1541b0330640c41802f05c0b41101f03c0740d81a0260480800f)]
theorem table49_0 : correct roots z49.1 d49_0 k49_0 = true := by decide +kernel
theorem single49_0 : fast roots z49.1 z49.2 d49_0 k49_0 1 = true := by decide +kernel
def q49_0 := quick z49.1 z49.2 d49_0 k49_0 2
theorem step49_0_0 : (pairRows.take 40).all q49_0 = true := by decide +kernel
theorem step49_0_1 : ((pairRows.drop 40).take 40).all q49_0 = true := by decide +kernel
theorem step49_0_2 : (((pairRows.drop 40).drop 40).take 40).all q49_0 = true := by decide +kernel
theorem step49_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q49_0 = true := by decide +kernel
theorem double49_0 : fast roots z49.1 z49.2 d49_0 k49_0 2 = true := by
  change pairRows.all q49_0 = true
  apply joinRows 40 step49_0_0
  apply joinRows 40 step49_0_1
  apply joinRows 40 step49_0_2
  exact step49_0_3
theorem checked49_0 : check roots z49.1 z49.2 d49_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table49_0 single49_0 double49_0
theorem pass49 : certify roots z49.1 z49.2 d49_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked49_0,Bool.and_self]
  · decide +kernel
theorem ready49 : ready (base roots) (OddTwo.Small.colour z49.1) z49.2 := word lab tri pass49
def z50 : ℕ × Shade := ((recBits% 11 0x1d075061840a81301a02c04614c21212414448149092022444488106184304600a214224445086108148248480880a81482804e06c0a814), 0)
def d50_0 : Data := ⟨![[(8, 3), (2, 6), (5, 1), (4, 8), (3, 5)], [(6, 8), (8, 4), (3, 2), (7, 1), (4, 5)], [(1, 2), (7, 3), (2, 5), (0, 6), (6, 1)], [(8, 5), (6, 6), (7, 7), (1, 1), (5, 3)]], ![[[40], [18, 40]], [[136]], [[5], [129], [68, 129]], [[258], [48, 258]]]⟩
def k50_0 : Cache := ![(recBits% 11 0x1a1d43686509a1141e832d45a4b4155aaa552aa14c29752ca5144a8850ea19429e43c6784f016b2d45a4ac1572ac550a494828e518a28f41e23c0658c81702dc5a0ae15a2ac550a814c2943d0790f01a0330640bc1702d8590ac1541a8340660c81782e05a0881001e03a0700d8130240440800f),(recBits% 11 0x1a1d4368650aa1342283d055a4b45682ac550a614b295528a25432853c878cf11e12d85acb49582ae558aa94929051c798f21e23c0660cb1923205c0b716a2d0570ad1582a8540a714c2943d8790f019c330640ba1702d85a0ae1582a83606a0cc190310600b81102104007c0e81c0360680c8130240440800f),(recBits% 11 0x68750ca1742683d06a0ab51692d0558aad552a8530a5d4a28950e78cf11e13c05acb51682ae554aa14728c5147a0f31e43c4780cc194324640b816e2d4570ad1582ac548a614a1f03d87a0f21e0340670ca1902f05d0b815c2b05506c0d41a0330620bc1702d0440840f81d03204c08810),(recBits% 11 0x68750ca13422832d45a6b41562ab552aa14c29752aa5144a8850ca14f19e23c05acb51682b055caa14929051ca28f31e23c0658ca1902dc5b0b51682b0558aa15029c5307c0f61e83c8780d019c330650c81702d85a0b215c2b05506c0cc190310600bc1702d0440800f81e03806c0d0190260440800f)]
theorem table50_0 : correct roots z50.1 d50_0 k50_0 = true := by decide +kernel
theorem single50_0 : fast roots z50.1 z50.2 d50_0 k50_0 1 = true := by decide +kernel
def q50_0 := quick z50.1 z50.2 d50_0 k50_0 2
theorem step50_0_0 : (pairRows.take 40).all q50_0 = true := by decide +kernel
theorem step50_0_1 : ((pairRows.drop 40).take 40).all q50_0 = true := by decide +kernel
theorem step50_0_2 : (((pairRows.drop 40).drop 40).take 40).all q50_0 = true := by decide +kernel
theorem step50_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q50_0 = true := by decide +kernel
theorem double50_0 : fast roots z50.1 z50.2 d50_0 k50_0 2 = true := by
  change pairRows.all q50_0 = true
  apply joinRows 40 step50_0_0
  apply joinRows 40 step50_0_1
  apply joinRows 40 step50_0_2
  exact step50_0_3
theorem checked50_0 : check roots z50.1 z50.2 d50_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table50_0 single50_0 double50_0
theorem pass50 : certify roots z50.1 z50.2 d50_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked50_0,Bool.and_self]
  · decide +kernel
theorem ready50 : ready (base roots) (OddTwo.Small.colour z50.1) z50.2 := word lab tri pass50
def z51 : ℕ × Shade := ((recBits% 11 0xe808630c20540880ec2984a4144484908205408604c012224044c830c31422284488810c214310610c01482884a08c1101581802c0540a00d), 5)
def d51_0 : Data := ⟨![[(8, 6), (6, 2), (2, 4), (3, 1), (1, 0)], [(7, 7), (6, 1), (8, 4), (4, 3), (2, 2)], [(3, 6), (4, 1), (7, 8), (8, 7), (5, 4)], [(1, 3), (7, 0), (8, 2), (6, 7), (0, 1)]], ![[[6]], [[144], [65, 144]], [[24], [48], [136]], [[3], [129]]]⟩
def k51_0 : Cache := ![(recBits% 11 0xd0da1942e84d08a0f4196a2d35a4b41562a9550a614ba95528a254428750ca14f21e33c4780b616a2d0560ab954292520a28f41e63c8788f0198328640b716a2d0568ac1562a8548a814e2983e07a0f21e0340670ca1742d85a0b21602b8560aa0d01983205e0b81681f03c0740e01a0320480880f),(recBits% 11 0x68750da1742a84d08a0d415692d1558aad54a9752ca5544a8750c790f11e02d85acb51682ae558aa1492905147a0f21e23c0658ca1923205b8b616a2d0570ad1582ac548a814e2985287c0f41e4330650c81782d85a0b215c2b05506c0d41a0330640c41802f05c0b41082003c0700d81a0240440800f),(recBits% 11 0x343a8650ba15426835055a8b4d682ab552a614ba95528a254428650a78cf11e13c05b0b596a2d2560ab9552a8520a394628a3cc780cb1943245b8b616a2d0560ab1542a0538a60f81e8340670cc1742e05a0b21602b85506c0d4198310600bc170220420800f01d0360680c8130240440800f),(recBits% 11 0xd0ea1b42e84506a0ab5169ad0558aad552a8530a5d4b294510a1cf21e23c25b0b51692d0560ab1552a851ca31451e83cc790f11e0330658c91902e05b8b61682b8560ab15029c530a50f81e83c8780d019c330650c81782e85c0b61602b8560aa0d81a8340660c01782d0420800f81b03406409010)]
theorem table51_0 : correct roots z51.1 d51_0 k51_0 = true := by decide +kernel
theorem single51_0 : fast roots z51.1 z51.2 d51_0 k51_0 1 = true := by decide +kernel
def q51_0 := quick z51.1 z51.2 d51_0 k51_0 2
theorem step51_0_0 : (pairRows.take 40).all q51_0 = true := by decide +kernel
theorem step51_0_1 : ((pairRows.drop 40).take 40).all q51_0 = true := by decide +kernel
theorem step51_0_2 : (((pairRows.drop 40).drop 40).take 40).all q51_0 = true := by decide +kernel
theorem step51_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q51_0 = true := by decide +kernel
theorem double51_0 : fast roots z51.1 z51.2 d51_0 k51_0 2 = true := by
  change pairRows.all q51_0 = true
  apply joinRows 40 step51_0_0
  apply joinRows 40 step51_0_1
  apply joinRows 40 step51_0_2
  exact step51_0_3
theorem checked51_0 : check roots z51.1 z51.2 d51_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table51_0 single51_0 double51_0
theorem pass51 : certify roots z51.1 z51.2 d51_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked51_0,Bool.and_self]
  · decide +kernel
theorem ready51 : ready (base roots) (OddTwo.Small.colour z51.1) z51.2 := word lab tri pass51
def batch : Palette := [z48, z49, z50, z51]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready48
  · exact ready49
  · exact ready50
  · exact ready51
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B48

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B52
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

def z52 : ℕ × Shade := ((recBits% 11 0x7405428650c61840961688910a1240a608c0112222410610c1142280488870c6140250490901142202a0500980c81802c0500700d), 0)
def d52_0 : Data := ⟨![[(1, 4), (8, 8), (7, 5), (6, 2), (5, 7)], [(5, 4), (1, 1), (0, 7), (8, 5), (7, 3)], [(2, 8), (6, 7), (4, 2), (3, 1), (8, 3)], [(7, 7), (8, 6), (3, 2), (6, 3), (4, 5)]], ![[[96], [258], [96, 258]], [], [[20], [24]], [[136], [17, 136], [96, 136]]]⟩
def k52_0 : Cache := ![(recBits% 11 0x343a86509a1141e82ad45a6b45682ac556aa55429852ea5544a8650a784f016c2d45a4b41582ac554aa14928e518a28f31e43c4780cb194324640b616a2d0568ac1562a0538a50f81ec3d0780d019c330650c81742e05b0b21602b8560aa0d81a8330620c01782e0440841001f03a0700d01902604808810),(recBits% 11 0x343a8650aa1341a82ad35a4b45682ab554aa55429752ca554428650a790f11e12d85acb51692d0560ab9562aa550a494828a3d0798f21e232c650c91702dc5b0b515c2b4560a91502983e07b0f41e43c0680ce1983205e0ba1682c0560aa0d81a0320620c0170210400780e81a03204c0900f),(recBits% 11 0xd0da1742a84507a0d4156a2d35a2b41562aa552aa14c29752ca5544a8850ca14f21e33c4780b616a2d0560ab95629251ca28f41e63c4780ca1923205c0b716a2b8568ac1562a8548a814e2983e0790d01942f05d0b41602b05506c0d0198320620bc1702d0420800f81d03806c0d0130240440800f),(recBits% 11 0x1a1d43685509a1141e82ad35a4b45562ab530a5d4b295512a21431e23c2780b61692d0560ab15429251ca31451e63c8780cc1923205c0b716a2d0570ad1582ac550a915029c530a50f61e43c0670cc1943205d0b816c2b8560aa0d4198320620c01702d0440800f81e03806c0d0190260480880f)]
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
def z53 : ℕ × Shade := ((recBits% 11 0x740542a830ca1840680b01184b0848484d03205246448828c314228049091120228430840c21442804a0921201502904c0640a00f), 0)
def d53_0 : Data := ⟨![[(1, 1), (6, 7), (5, 2), (4, 5), (8, 4)], [(4, 1), (7, 2), (3, 7), (6, 5), (8, 8)], [(8, 3), (7, 7), (3, 1), (1, 5), (2, 6)], [(7, 5), (8, 2), (5, 6), (6, 1), (0, 3)]], ![[[18], [34]], [[24], [72], [72, 144]], [[10], [10, 257]], [[33], [65], [129]]]⟩
def k53_0 : Cache := ![(recBits% 11 0x1a1b43285d08a0f415692d15a0ab155aaa552aa14c29752ca554a289510a1d432853c878cf016c2d65a8b41572ac550a494828a3d0788f019832c648c81702dc5a0ad1562a4530a50f81e43c0680cc1943205e0b81642b8560aa0d81a8340660c01782e05a0881081f03a0700d81a02604808810),(recBits% 11 0x686d0ca1742a84506a0ab5169ad2558aad5429752ca5144a8850ea14f21e23c2780b49682b0558aa95429251ca28f31e43c4660cb1923205c0b716a2d0570ad1582ac550a914e2985287c0f61a0338660ca1782e85b0b21602b85606c0d4198320620c01702d0440841001e03a0700d81a0240440800f),(recBits% 11 0x343a8650ba1342283ad45a6b49682ac556aa14ba96528a2143a853c878cf11e13c05b0b59692d055cab1552a8524a414728c5147a0f31e43c4780cc1963245b8b61682b8560ab1542a4538a614a1f03d8790f019c330650bc1702d0590b015c2b0550660c81883005c0b41001f03c0700d0190260440800f),(recBits% 11 0x343a86d0ca1542283d055a8b4d692d1558aad552a9530a5d4b295510a18f21e13c05b0b51692d0560ab1552a851ca28f41e63c4780cb1923205c0b716a2d0570ad1562a8540a60f81ec3d0780ce198328640bc1742e05b0b41602b8560aa0d81a8330640c01782e05a0881082003c06c0d0190240440800f)]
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
def z54 : ℕ × Shade := ((recBits% 11 0x6a154086502203405612c212122244084908a0640a810c012224244888910184304600a1126228448861081802884b08a1101502905009c0a00d), 1)
def d54_0 : Data := ⟨![[(7, 2), (3, 3), (0, 4), (8, 7), (2, 5)], [(2, 3), (8, 8), (1, 4), (4, 6), (6, 2)], [(3, 0), (8, 2), (6, 4), (5, 3), (7, 8)], [(4, 0), (6, 8), (8, 3), (1, 5), (5, 4)]], ![[[129], [136], [136, 257]], [[18], [20], [18, 68]], [[40], [40, 144]], [[18]]]⟩
def k54_0 : Cache := ![(recBits% 11 0x343a8650ba15426835055a8b4d68aab554a5d4b295512a18f21e33c4784f016c2d65a8b41562aa550a494828c5147a0f21e23c0660cb1942dc5b0b51682b8568ac1562a8540a614a1f03d87a0f019c330650bc1742e05b0b41642c05506c0d0190310600b41082003e0780e01a03204c09010),(recBits% 11 0x1a1d43685509a0f4156a2d15a0ab155aaa552aa14c29652aa254428750ca14f19e23c2780b51692d055cab15529051ca31451e83c8788f0196328648c81702dc5b0ae1562a8548a814e2985287c0f41e43c0660ca1782d0590ae1581b0350660c81883005e0b41102103e0740e01b0340480800f),(recBits% 11 0x1a1d4368650aa1342283d055a6b45682ab554aa54ba9652aa514428750ca14f21e13c05b0b59692b055caa954292520a30f41e43c4780cc1942d85a8b415c2b0558aa15229c530a50f81ec3d0790d019c330640ba1702d85a0b215c2b05506c0d41a0330600bc170220420800f81d03806c0d0190260480880f),(recBits% 11 0x343a85d0aa13422835055a6b4968aac554aa55429852ea594aa94512a2143a8650a78cf11e02d85acb51682b055cab154292520a38f31e43c4658ca1923205b8b61682b0558aa14e2985287c0f61e83c8680ce1983285e0b81642c05606c0d0198320620c01782d0440800f81d03806c0d0190260440800f)]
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
def z55 : ℕ × Shade := ((recBits% 11 0x6a14328630c204c06808c2984a4344284908205408608c012320830451093112220430850c21802804a090118228440500680a80f), 2)
def d55_0 : Data := ⟨![[(2, 3), (5, 1), (3, 5), (1, 7), (8, 6)], [(4, 6), (6, 3), (7, 4), (8, 8), (5, 7)], [(4, 0), (7, 7), (8, 1), (0, 4), (3, 6)], [(6, 7), (2, 6), (7, 1), (8, 3), (1, 0)]], ![[[10], [34], [34, 257]], [[144], [34, 144], [96, 144]], [[9], [17], [10, 17]], [[68], [68, 129]]]⟩
def k55_0 : Cache := ![(recBits% 11 0x68650ba15422835055a8b4d692d15a0ab155aa9550a614ba95512a2143a863c878cf016c2d65a4b41582ae558aa94929051ca28f41e63c8780cc1963205c0b716c2b8560a814e2943e07b0f21a0338660bc16c2d0590ae1582a8360640c41802e05a0881001f03a0700d81a0260440800f),(recBits% 11 0x343a8650ba1542683d06a0ab5168aac556aa55429852ea554a289510a14f19e23c05b0b51682b055cab154292520a39451e63c8788cb1923205b0b51682b4560aa15029c5307c0f61e8340670cc1942f05d0b816c2c0570ac0d81a8340660c81883005e0b81682204207c0f01d03806c0d0190260440800f),(recBits% 11 0xd0ea1b42e85509a0d4156a2d35a4aad552a8530a5d4b294512a1d429e43c6788f09e02d65a8b49682b055cab155292518a28f41e63c8788ca1923205c0b716c2d45a0ae15a2b0558aa14e2985287b0f41e4340670ca1782e85c0b61642b8350660c81782e0440800f81e03a06c0d0190260440800f),(recBits% 11 0x1a1942e85509a0f41a82ad45a6b45682ac556aa55429852ea5144a8650a790f19e23c25b0b596a2d255cab1492905187a0f31e43c4780cc196328648c81702dc5b0b41582ac550a915029c5287c0f41e43c0680ce1902e85c0b61682c8580ae1581a8330640c01782e05a0841001e03a0700d8190240440800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B52

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B56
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

def z56 : ℕ × Shade := ((recBits% 11 0x7404318150260440680ac2920a23424845032054086049112022444488107186288508a01222404508910c210308600a41402404604806c0680c), 7)
def d56_0 : Data := ⟨![[(8, 3), (3, 4), (4, 6), (7, 5), (5, 0)], [(6, 1), (8, 4), (7, 3), (0, 2), (1, 5)], [(2, 1), (5, 4), (8, 8), (3, 6), (6, 3)], [(7, 0), (2, 4), (6, 6), (1, 2), (8, 5)]], ![[[24], [24, 33]], [[3]], [[36], [36, 136], [36, 257]], [[132]]]⟩
def k56_0 : Cache := ![(recBits% 11 0x1a1d4368650ba13422832d45a2b41562aa550a614aa94512a1d432853c6788f09e02d85a8b41582ae558aa954292520a394628a3cc788f0196328640b716c2d4568ab15429c530a50f81ec340650c81782e85b0b41642c05506a0d0190310600bc168220420800f81e03806c0d01902604808810),(recBits% 11 0xd0da1942a84d07a0ab5168ad0558aad54aa8530a5d4aa94512a19429e43c4784b596a2d2560ab9562aa524a39461e83cc790f11e0330658ca1923205c0b716a2d0568ac1562a8538a614a1f03d8790f019c330650c81742e05b0b215c2a8350680cc1903105e0b81082003e0780e81b0340640800f),(recBits% 11 0x343a86d0ba15426835055a8b4d692d15a0ab154aa8530a594aa89510a1d432853c6788f016a2d25a0ab9562aa520a31451e83cc780cc1943205b8b615c2b0550a915029c5287a0f21e0340670cc1942f05d0b816c2c8580ae1541b0340660c81882f05c0881081f03a0700d81a0240440800f),(recBits% 11 0x343285d0aa1141a82ad45a4b45562ab554aa54c297512a2143a863c8784f016b2d25a0ac1572a8524a414628a3d0798f21e23c0660cb194324640b816e2d85a0ae1562a8540a714c2943e07b0f41e43c0670cc1902f05c0b61682c8580ae1541b0340660c41802f05c0b41102003c0740e01b0260440800f)]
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
def z57 : ℕ × Shade := ((recBits% 11 0x740542a8350219430816c2984a2244288108a1040e60891904182300510a112621430051094120230450520980d01602a0500680c), 0)
def d57_0 : Data := ⟨![[(3, 3), (1, 1), (5, 5), (8, 2), (7, 4)], [(6, 3), (8, 6), (2, 1), (4, 4), (0, 5)], [(2, 6), (6, 2), (1, 7), (7, 5), (8, 4)], [(4, 8), (8, 3), (6, 5), (7, 2), (5, 7)]], ![[[10], [10, 96]], [[17], [65], [17, 132]], [[6]], [[48]]]⟩
def k57_0 : Cache := ![(recBits% 11 0x1a1d43285509a0f41a82ad35a4b45682ab554aa54ba9652aa2143a8650a78cf09e02d85acb51692b055cab1552a8524a414728a3d0798f119832c648b816e2d45a0ae15a2a8548a614a1f03d87a0d0198328640bc1742d0590b015c2b05506c0d01802f05c0841001e03a0700d81a03204c09011),(recBits% 11 0x343a86d0ca1542283d055a8b4968ad0558aad552a9550a614ba95510a1d432853c8788f096c2d65a8b49582ae554a41461e83c8788cc196328640b816e2d45a0ae15a2b0558aa15029c530a50f81e43c0680ca1902e05b0b415c2a83606a0d01983205e0b81682203e0780e01a03204808810),(recBits% 11 0x343685d0aa1141e835055a8b4968ad0558aa55429852ca5544a8750ca14f19e23c05b0b596a2d0560ab956292520a39451e83cc790f11e0330658ca1922e05b8b616a2b8568ab1542a4540a714a1f03d87a0f21e0340670cc1782d85a0b21602b85606c0d41903005e0b81682103e0740e01a0260480800f),(recBits% 11 0xd0ea1b43284d08a0f4156a2d25a2aa954aa8530a594a28950ea18f19e13c05b0b59692b055caa954292520a31451e63c8658ca1923205b8b616a2b4560ab15429c530a50f81ec3d0790d01983285e0ba16c2c8580ae1581b0340660c81883005e0b8168220420800f81e03806c0d0190260480880f)]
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
def z58 : ℕ × Shade := ((recBits% 11 0x3a0ea1541a810c60330a6108851021240a604c0122220418828c11242444808a108188308510a0120230440540a4140270340640680c), 0)
def d58_0 : Data := ⟨![[(1, 2), (5, 6), (8, 5), (2, 8), (7, 1)], [(4, 8), (3, 1), (6, 2), (8, 6), (2, 5)], [(7, 7), (4, 4), (6, 8), (3, 5), (8, 3)], [(5, 5), (1, 8), (7, 6), (8, 1), (0, 7)]], ![[[6]], [[24], [68], [24, 68]], [[72], [136]], [[33], [6, 33]]]⟩
def k58_0 : Cache := ![(recBits% 11 0x68750da1742684506a0ab4d692d15a0aad552a9550a594aa94510a1d431e43c6788f016c2d65a8b49682ac554aa14929051ca28f41e63c8660cb1943205c0b61682b8568ac15029c5287c0f61e83c0680cc1943205d0b816c2c8580ac1541b0350680cc1882f05c0b41102003a06c0d01902604808810),(recBits% 11 0x68750ca1742a84d07a0d4156a2d35a4b45562ab554aa14ba9652aa5144a8850ca14f21e33c2780b616b2d055caa14928c5147a0f31e2330658ca1902dc5b0b51682b8568ac1562a8548a814e2943e07a0ce1983285e0ba1702c0570ac0d81a8340640c41802f04007c0f01c0360680c8130240440800f),(recBits% 11 0x686d0ca1742a84507a0ab5169ad2554aa54c29752ca254428750c78cf09e02d85a0ac1572aa550a494828c5147a0f31e43c0660ca1923205c0b716c2d4570ad1582a8548a814e2985287c0f41e0338660c81782e85c0b41642b85506c0d01983105c0b41102104007c0f01d03806c0d0190240440800f),(recBits% 11 0x1a1d43285507a0d4156a2d35a2b41562ab552aa14c29752aa514428650a790f19e23c25b0b596a2d25a0ac1562aa550a414628a3d0798f21e2330658ca1922dc5b0b515c2b4560a714c1f03d8790f01a0338660ca1902f05c0b41602b85606a0d01903005e0b41102103c0700d81a0320480880f)]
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
def z59 : ℕ × Shade := ((recBits% 11 0x3a0b40d4286102604407614c21212414808851021240a60489111220418828c118028c45089110218420620c01482884b0880a8130250480640a814), 3)
def d59_0 : Data := ⟨![[(8, 5), (7, 0), (1, 1), (6, 8), (4, 2)], [(0, 4), (3, 6), (2, 5), (8, 7), (5, 1)], [(2, 8), (8, 0), (3, 2), (1, 6), (7, 1)], [(6, 1), (5, 4), (4, 0), (8, 2), (7, 8)]], ![[[18]], [[9], [33], [9, 36]], [[6]], [[96], [18, 96], [96, 144]]]⟩
def k59_0 : Cache := ![(recBits% 11 0x68750da1742683d065a6b49682ac556aa95429852ea594a28850ea14f11e13c05b0b51682b0558aa95429251ca31451e63c8788f0198328648c81702dc5b0b415c2b4558aa1522a0538a60f61e83c8670cc1943205b0b41602b05506c0d4198320620c01782e05a0840f81e03a0700d81a03204c0900f),(recBits% 11 0xd0ea1942e85509a0f4196a2d25a2b41562ab554aa14c29752aa254428750c78cf11e13c05b0b596a2d0560aa954292520a38f31e43c4780cb1943205b8b51682b0558aa1502983e07b0f01a0338640bc1742e05b0b41602b85606c0d41a03105e0881081f03c0740e01a02604808810),(recBits% 11 0x1a1d43285509a1141d69ad25a2b4155aa9550a5d4b295510a19429e43c6784f016c2d65a0ac1572ac554a494728c5147a0f31e43c4780cc1963245c0b716c2b8560ab1542a4540a714c2943e07b0f21e0340660ca1782e05b0b015c2b05506c0cc190310600b81682203e0740e01b03404c0880f),(recBits% 11 0x68750ca1742a83d06a0ab4d68ad0556aa954aa852ea594a28750ca14f21e22d85acb49582ae558aa94929051ca30f41e63c0658ca1902e05b8b415c2b4560aa1522a0538a50f81ec3c8780d019c328640ba16c2d0590b01581b0350680c81883005e0b81682204007c0f01d03806c0d0190260480800f)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B56

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B60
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

def z60 : ℕ × Shade := ((recBits% 11 0x1a85506a043186102a04406614c25202224428810920640860891120226410610c01442844888b10a2103084a08e0a00d0190300580a80d), 4)
def d60_0 : Data := ⟨![[(4, 3), (8, 6), (6, 2), (7, 8), (5, 1)], [(7, 3), (0, 7), (8, 8), (4, 6), (2, 1)], [(8, 1), (1, 0), (6, 3), (7, 2), (3, 8)], [(2, 5), (5, 7), (6, 0), (8, 2), (1, 3)]], ![[[144]], [[5], [17], [144]], [[10]], [[6], [36], [258]]]⟩
def k60_0 : Cache := ![(recBits% 11 0x68750da1942a84d08a0f415692d1558aa954aa8530a594aa94512a1d432853c6784f016c2d65a4b41582aa550a414628a3cc790f1196328640b716a2d0560ab1542a0538a60f81ec3c8680ce1983285e0ba1702d8590ae1581a8340660c81883005e0b8168220420800f81e03a0700d8190260480800f),(recBits% 11 0x343a86d0ba15426845055a4b45562ab554a5d4b295512a21439e43c6788f09e02d85acb51692d055caa95429051ca28f41e43c4780cc194324640b716c2d45a0ae15a2ac550a915029c3e07a0f21e0330650c81782e05b0b41642a8350680cc190310600bc168210400780d8190260480880f),(recBits% 11 0x68750da1942684507a0cb51692d1554aa55429852ca554a28950ea19429e43c6784f016b2d25a0ab9552a8524a41461e83cc790f11e032c650c91902e05b0b51682b4560aa1522a0530a50f41e43c0680ce1983205e0ba1702d0580ae1582a8350680c01782d0440841001e03a0700d81a03204c0880f),(recBits% 11 0x1a1942e84d07a0d4156a2d35a4b45682ac556aa95429852ea594aa89510a1d431e43c6780b616b2d2560ab955292520a31451e83cc790cc196328640b816c2b4560aa15029c5287c0f41e43c0680ce1942e85c0b61682c8580ae1582a8350680cc190310600b8168210400740e01b0340440800f)]
theorem table60_0 : correct roots z60.1 d60_0 k60_0 = true := by decide +kernel
theorem single60_0 : fast roots z60.1 z60.2 d60_0 k60_0 1 = true := by decide +kernel
def q60_0 := quick z60.1 z60.2 d60_0 k60_0 2
theorem step60_0_0 : (pairRows.take 40).all q60_0 = true := by decide +kernel
theorem step60_0_1 : ((pairRows.drop 40).take 40).all q60_0 = true := by decide +kernel
theorem step60_0_2 : (((pairRows.drop 40).drop 40).take 40).all q60_0 = true := by decide +kernel
theorem step60_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q60_0 = true := by decide +kernel
theorem double60_0 : fast roots z60.1 z60.2 d60_0 k60_0 2 = true := by
  change pairRows.all q60_0 = true
  apply joinRows 40 step60_0_0
  apply joinRows 40 step60_0_1
  apply joinRows 40 step60_0_2
  exact step60_0_3
theorem checked60_0 : check roots z60.1 z60.2 d60_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table60_0 single60_0 double60_0
theorem pass60 : certify roots z60.1 z60.2 d60_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked60_0,Bool.and_self]
  · decide +kernel
theorem ready60 : ready (base roots) (OddTwo.Small.colour z60.1) z60.2 := word lab tri pass60
def z61 : ℕ × Shade := ((recBits% 11 0xe83a85506a043181502602c0461090520222440849089823004849011320a304510a1114218428840c41482804b08c114120190300580700c), 3)
def d61_0 : Data := ⟨![[(1, 7), (6, 6), (7, 4), (8, 0), (5, 1)], [(8, 4), (2, 7), (4, 1), (3, 8), (7, 2)], [(6, 0), (3, 7), (8, 1), (1, 2), (0, 8)], [(2, 1), (4, 0), (8, 5), (6, 4), (7, 7)]], ![[[34], [258]], [[24], [24, 132]], [[9], [10], [65]], [[20]]]⟩
def k61_0 : Cache := ![(recBits% 11 0x68750ca1341e835055a8b4d68ad0558aad54aa8530a5d4a28950ca14f19e23c05b0b596a2d0560ab9562a8524a414728a3cc790f11e032c650c816c2d45a0ad1562a0538a60f81ec3c8780d019c330650c81782e85c0b61642c0570aa0d81a0330600bc1702d0440841001f03a0700d01902604808810),(recBits% 11 0x343a86d0ca1742684507a0cb4d68ad0554aa55429752ca514428750ca14f21e33c4784f016c2d45a4b41582ac550a414728c514798f11e0330650c91902e05b8b61682b8568ac1562a4540a714a1f03c8680ce1902f05b0b41642c0560aa0d81a0330640c41702d0440841001e03a0700d8130240440800f),(recBits% 11 0xd0ea1742a84506a0ab5169ad25a2b41562ab554aa14c29752ca554a28850ea18f21e33c4784b616b2d455cab15528e5187a0f21e23c0660cb1943205c0b716c2d4570ac1562a8540a714a1f03d87a0f01a0338660ca1902e05b0b41602b8560aa0d81a03005a0881001f03c0700d81a0320440800f),(recBits% 11 0x68750da1742a84d08a0d41569ad25a0aad54aa852ea594aa8850ea14f21e13c05b0b51692d0560ab15529251ca31451e83cc790f019832c650c91902e05b8b615c2b0558aa15029c530a50f81e83c0680ce1782e85c0b41642c0570aa0d81a8340640c41802f05c0881082003e0740d81a0260480800f)]
theorem table61_0 : correct roots z61.1 d61_0 k61_0 = true := by decide +kernel
theorem single61_0 : fast roots z61.1 z61.2 d61_0 k61_0 1 = true := by decide +kernel
def q61_0 := quick z61.1 z61.2 d61_0 k61_0 2
theorem step61_0_0 : (pairRows.take 40).all q61_0 = true := by decide +kernel
theorem step61_0_1 : ((pairRows.drop 40).take 40).all q61_0 = true := by decide +kernel
theorem step61_0_2 : (((pairRows.drop 40).drop 40).take 40).all q61_0 = true := by decide +kernel
theorem step61_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q61_0 = true := by decide +kernel
theorem double61_0 : fast roots z61.1 z61.2 d61_0 k61_0 2 = true := by
  change pairRows.all q61_0 = true
  apply joinRows 40 step61_0_0
  apply joinRows 40 step61_0_1
  apply joinRows 40 step61_0_2
  exact step61_0_3
theorem checked61_0 : check roots z61.1 z61.2 d61_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table61_0 single61_0 double61_0
theorem pass61 : certify roots z61.1 z61.2 d61_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked61_0,Bool.and_self]
  · decide +kernel
theorem ready61 : ready (base roots) (OddTwo.Small.colour z61.1) z61.2 := word lab tri pass61
def z62 : ℕ × Shade := ((recBits% 11 0x740541a8102a04c06614c212124148088510212422608c098024444c828a2142248448870c01442504608a0ac130250480680c81802c0500680c), 4)
def d62_0 : Data := ⟨![[(4, 5), (8, 8), (5, 3), (2, 1), (6, 6)], [(3, 5), (6, 0), (8, 2), (1, 1), (7, 8)], [(8, 7), (1, 0), (5, 5), (3, 2), (6, 1)], [(7, 2), (0, 1), (2, 3), (4, 8), (8, 5)]], ![[[68], [48, 68]], [[10], [10, 65]], [[34], [96], [10, 96]], [[5], [20], [5, 144]]]⟩
def k62_0 : Cache := ![(recBits% 11 0xd0da1942a84d08a0f4156a2d35a4b45562ab552aa14b295528a254428750ca14f19e13c05acb51692d0558aa14828e518a28f41e63c4658c91902e05a8b415c2b4558aa1522a05287c0f41e4340660ca1782e85c0b61602b85606c0d41a0320620c01782e05a0881001f03c0740d81a0260480800f),(recBits% 11 0x1a1d42e85509a1141a82ad35a4b45682ab554aa54ba9652aa514428750a790f19e23c05b0b596a2ae558aa1492905147a0f31e43c0660cb1943245c0b716c2d45a0ae1562a8540a714c2943e07a0f21a0338650c81782e05b0b41642c0570ac1541a0330620c01782e0440800f81e03a0700d81a0260440800f),(recBits% 11 0xd0ea1b43284d08a0f4196a2d35a4b45562aa552aa14c29752ca554a289510a1d429e33c25a8b49682ae558aa95428e518a28f41e63c0660c91902e05b8b51682b8550a91502985287a0f21e0340660ca1902f05d0b81682c8580ae1582a8360680c81882f05c0881082003a0700d0190260480880f),(recBits% 11 0x1a1b43285d0aa1141e82ad45a4b45562ab552a614ba95512a21439e43c6788f09e02d85acb51692d0560aa954292520a38f41e43c4780cc196328648c81702dc5a8b415c2b4560ab15229c5287c0f41e0340650bc1702d85a0b215c2a8360680cc190310600bc1682204207c0f01c03204c0900f)]
theorem table62_0 : correct roots z62.1 d62_0 k62_0 = true := by decide +kernel
theorem single62_0 : fast roots z62.1 z62.2 d62_0 k62_0 1 = true := by decide +kernel
def q62_0 := quick z62.1 z62.2 d62_0 k62_0 2
theorem step62_0_0 : (pairRows.take 40).all q62_0 = true := by decide +kernel
theorem step62_0_1 : ((pairRows.drop 40).take 40).all q62_0 = true := by decide +kernel
theorem step62_0_2 : (((pairRows.drop 40).drop 40).take 40).all q62_0 = true := by decide +kernel
theorem step62_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q62_0 = true := by decide +kernel
theorem double62_0 : fast roots z62.1 z62.2 d62_0 k62_0 2 = true := by
  change pairRows.all q62_0 = true
  apply joinRows 40 step62_0_0
  apply joinRows 40 step62_0_1
  apply joinRows 40 step62_0_2
  exact step62_0_3
theorem checked62_0 : check roots z62.1 z62.2 d62_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table62_0 single62_0 double62_0
theorem pass62 : certify roots z62.1 z62.2 d62_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked62_0,Bool.and_self]
  · decide +kernel
theorem ready62 : ready (base roots) (OddTwo.Small.colour z62.1) z62.2 := word lab tri pass62
def z63 : ℕ × Shade := ((recBits% 11 0x1d05506a04328630c205c056129092022144081cc0122226418829041462484888a112220430840c21402504908c0a0130250340600a814), 8)
def d63_0 : Data := ⟨![[(5, 3), (7, 6), (1, 4), (0, 1), (8, 0)], [(7, 1), (6, 5), (2, 4), (5, 2), (8, 6)], [(2, 2), (8, 1), (3, 5), (7, 7), (6, 0)], [(8, 5), (6, 6), (1, 3), (3, 0), (4, 7)]], ![[[3], [3, 36], [3, 136]], [[36], [96], [36, 144]], [[132], [10, 132]], [[18]]]⟩
def k63_0 : Cache := ![(recBits% 11 0xd0da1742a83d06a0ab5169ad25a0ab155aaa52ea594a28950ea14f21e23c25b0b59692d0560ab9562aa550a494728c514798f21e2330658ca1922e05b8b615c2b4558a914e2983e07b0f41e43c0680cc1943205e0ba1682c8560aa0d8198320620bc1682204207c0f01d0360680800f),(recBits% 11 0xd0da1942e85507a0d4156a2d35a4ab155aaa552a614ba95512a2143a863c8788b616b2d0560ab954292520a39451e83c8788f0198328648c816a2d0570ac1562a8548a714a1f03d0790f01a0338650ba1702d85a0b21602b05506c0d41a0330600bc1702d0440840f01d0380680c8130240440800f),(recBits% 11 0xd0ea1b43285509a1141d6a2d15a0ab154aa852ca5544a8750ca14f19e23c05acb49682ae558aa94728c514798f21e23c0660cb1923205c0b716c2d4570ac1562a8548a814c2943e07b0f21a0338660bc1742e05b0b41642c0570ac1541b0350640c41802e05a0881081f03a0700d81a0240440800f),(recBits% 11 0x343a86d0ba1342283d065a6b4968aac552aa14c29652aa5144a8850ea19429e43c6788f016c2d45a0ac1572ac550a414728a3c8788f0198328648c81702dc5b0b415a2ac550a915029c5307a0f21e0338660ca1902e85a0b015c2b05506c0cc1903105e0b41102103e0740e01a03204c0800f)]
theorem table63_0 : correct roots z63.1 d63_0 k63_0 = true := by decide +kernel
theorem single63_0 : fast roots z63.1 z63.2 d63_0 k63_0 1 = true := by decide +kernel
def q63_0 := quick z63.1 z63.2 d63_0 k63_0 2
theorem step63_0_0 : (pairRows.take 40).all q63_0 = true := by decide +kernel
theorem step63_0_1 : ((pairRows.drop 40).take 40).all q63_0 = true := by decide +kernel
theorem step63_0_2 : (((pairRows.drop 40).drop 40).take 40).all q63_0 = true := by decide +kernel
theorem step63_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q63_0 = true := by decide +kernel
theorem double63_0 : fast roots z63.1 z63.2 d63_0 k63_0 2 = true := by
  change pairRows.all q63_0 = true
  apply joinRows 40 step63_0_0
  apply joinRows 40 step63_0_1
  apply joinRows 40 step63_0_2
  exact step63_0_3
theorem checked63_0 : check roots z63.1 z63.2 d63_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table63_0 single63_0 double63_0
theorem pass63 : certify roots z63.1 z63.2 d63_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked63_0,Bool.and_self]
  · decide +kernel
theorem ready63 : ready (base roots) (OddTwo.Small.colour z63.1) z63.2 := word lab tri pass63
def batch : Palette := [z60, z61, z62, z63]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready60
  · exact ready61
  · exact ready62
  · exact ready63
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B60
