module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B96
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

def z96 : ℕ × Shade := ((recBits% 11 0x740e80a8550618c0a81302203b0a44084d03205304604c0121240414608a3120218420620c0148288500961101502904c0941201a0300580680c), 7)
def d96_0 : Data := ⟨![[(4, 4), (6, 1), (3, 0), (1, 2), (8, 5)], [(0, 0), (8, 4), (6, 8), (5, 6), (4, 3)], [(2, 3), (8, 0), (7, 5), (1, 1), (3, 4)], [(7, 2), (5, 4), (8, 1), (2, 6), (6, 5)]], ![[[24], [24, 65]], [[257], [48, 257]], [[6], [136], [68, 136]], [[36], [36, 65]]]⟩
def k96_0 : Cache := ![(recBits% 11 0x1a1942e85508a0f41a82ad45a6b45562ab550a614ba9652aa5144a8850ea19429e43c6788f016c2d65a0ac1572a8524a39451e83c8788cc196324640b816e2d85a0ae1562a8540a714c2943d8790d019c330650bc1702d8590b015c1b0330640c41802e05a0800f81e03a0700d81a0260440800f),(recBits% 11 0x68750da1942a84d085a6b4968aac556aa954aa8530a5d4aa94512a1d431e43c2780b59692d0560ab955292520a30f21e23c0660c91902e05b0b51682b8560ab15229c5307b0f41e43c0670cc1943205d0b61682c0570ac0d81a0330640c41802f05c0881082003e0780e81c03604808810),(recBits% 11 0x1a1d43285509a1141e82ad45a6b4154aa8530a5d4aa89510a19429e43c6788f09e02d65a8b49582ae558a494828e518a28f41e63c8788f0196328648c81702d85a8ae1582a8548a814c2943d8790f01a0338660ca1782e05b0b41642b8560aa0d0198320600bc1702d04407c0e01b03404c08810),(recBits% 11 0x343a86d0ba1542684506a0ab5169ad25a2ab155aa9530a594aa8950ea18f19e23c05acb51692d0558aa95429051ca30f41e63c8660cb1943205c0b415c2b4560aa15029c5287b0f41e43c0680cc1943205e0ba1702d85a0b21602b05506c0d0198320620c01782e05a0800f81e03a06c0c8130240440800f)]
theorem table96_0 : correct roots z96.1 d96_0 k96_0 = true := by decide +kernel
theorem single96_0 : fast roots z96.1 z96.2 d96_0 k96_0 1 = true := by decide +kernel
def q96_0 := quick z96.1 z96.2 d96_0 k96_0 2
theorem step96_0_0 : (pairRows.take 40).all q96_0 = true := by decide +kernel
theorem step96_0_1 : ((pairRows.drop 40).take 40).all q96_0 = true := by decide +kernel
theorem step96_0_2 : (((pairRows.drop 40).drop 40).take 40).all q96_0 = true := by decide +kernel
theorem step96_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q96_0 = true := by decide +kernel
theorem double96_0 : fast roots z96.1 z96.2 d96_0 k96_0 2 = true := by
  change pairRows.all q96_0 = true
  apply joinRows 40 step96_0_0
  apply joinRows 40 step96_0_1
  apply joinRows 40 step96_0_2
  exact step96_0_3
theorem checked96_0 : check roots z96.1 z96.2 d96_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table96_0 single96_0 double96_0
theorem pass96 : certify roots z96.1 z96.2 d96_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked96_0,Bool.and_self]
  · decide +kernel
theorem ready96 : ready (base roots) (OddTwo.Small.colour z96.1) z96.2 := word lab tri pass96
def z97 : ℕ × Shade := ((recBits% 11 0x741542a835021943181301d84b08482889102133064488810620a308608a11222404508810818c280460880a01301a02a0380680c), 2)
def d97_0 : Data := ⟨![[(8, 3), (3, 7), (1, 8), (2, 0), (7, 6)], [(6, 1), (3, 3), (1, 6), (5, 7), (8, 5)], [(8, 0), (2, 7), (6, 4), (4, 3), (7, 1)], [(7, 7), (5, 0), (8, 1), (4, 4), (0, 3)]], ![[[132]], [[10], [34], [34, 72]], [[20], [20, 72]], [[33], [129], [20, 129]]]⟩
def k97_0 : Cache := ![(recBits% 11 0xd0ea1b42e84d08a0cb4d692d15a0aad552a852aa5143a8650a790f19e13c05b0b51682b0558aa95429051ca31451e63c8788f019832c650c81702d85a8ae15a2ac550a915029c530a50f81ec3c0680cc1943205e0b61682c8580ae1582a83606a0c81883005e0b41101f03c0740d81a03204c0900f),(recBits% 11 0xd0da1742a84507a0d4156a2d35a4b45682ab554aa14c29752ca554a289510a1d432853c8788f096c2d65a8ab9562aa524a41461e83c4780cc1943205c0b61682ac550a914e2983e07b0f41e0340670cc1942f05d0b61682c0570ac1541b0350620c01782d0440840f81e03a0700d81a03204c0800f),(recBits% 11 0x1a1d4368650ba1342283d065a4b45682ab554aa55429752ca514428750c790f19e13c05b0b59692b055caa149290518a28f41e43c4780cc196328648c81702d85a0ae15a2b0558aa15029c530a50f81e83c8780cc1902f05c0b61642b8560aa0d41a0330640c41802e05a0881081e03a0700d8190260480880f),(recBits% 11 0x1a1d43685d0aa1141a82ad45a4b45562ab554aa54c29752ca55442873c878cf11e02d85acb51682b055cab1552a8520a394628a3d0790f019832c650c816e2d85a0ae15a2b0550a814a1f03d0790f01a0328640bc1702d0570ac1541b0350660c81782e05a0881001f03c0700d81a03204808810)]
theorem table97_0 : correct roots z97.1 d97_0 k97_0 = true := by decide +kernel
theorem single97_0 : fast roots z97.1 z97.2 d97_0 k97_0 1 = true := by decide +kernel
def q97_0 := quick z97.1 z97.2 d97_0 k97_0 2
theorem step97_0_0 : (pairRows.take 40).all q97_0 = true := by decide +kernel
theorem step97_0_1 : ((pairRows.drop 40).take 40).all q97_0 = true := by decide +kernel
theorem step97_0_2 : (((pairRows.drop 40).drop 40).take 40).all q97_0 = true := by decide +kernel
theorem step97_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q97_0 = true := by decide +kernel
theorem double97_0 : fast roots z97.1 z97.2 d97_0 k97_0 2 = true := by
  change pairRows.all q97_0 = true
  apply joinRows 40 step97_0_0
  apply joinRows 40 step97_0_1
  apply joinRows 40 step97_0_2
  exact step97_0_3
theorem checked97_0 : check roots z97.1 z97.2 d97_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table97_0 single97_0 double97_0
theorem pass97 : certify roots z97.1 z97.2 d97_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked97_0,Bool.and_self]
  · decide +kernel
theorem ready97 : ready (base roots) (OddTwo.Small.colour z97.1) z97.2 := word lab tri pass97
def z98 : ℕ × Shade := ((recBits% 11 0x740e80a8550619430816c252124148088910a043064849011020c414820a0124228440850c414c2404508809c0d0190300580a80e), 0)
def d98_0 : Data := ⟨![[(1, 6), (3, 7), (8, 4), (2, 2), (7, 5)], [(4, 2), (7, 4), (6, 5), (1, 3), (8, 7)], [(8, 1), (5, 6), (3, 2), (6, 4), (4, 5)], [(7, 8), (5, 7), (0, 5), (8, 2), (2, 3)]], ![[[6], [136], [36, 136]], [[144], [34, 144], [72, 144]], [[24], [40]], [[33], [20, 33]]]⟩
def k98_0 : Cache := ![(recBits% 11 0x68750da1742684506a0ab4d692d0556aa94b295528a2143a8650a790f19e23c2780b616b2d45a0ac1562aa550a494828e5147a0f31e43c4780cc196328640b816a2d0568ac1562a4538a614a1f03d8780d0198328640bc1742e05b0b21602b8560aa0d81a8340620c01782d0440800e81b03404c09010),(recBits% 11 0x1a1942e85508a0f41a82ad35a4ab155aaa550a614ba96528a254428750a790f19e13c05b0b49682b055caa954290518a28f41e63c8788cc196328648c81702dc5b0b415c2ac550a915029c5307c0f61e8340670cc1942f05c0b61642b85606c0d0198320620c01782e05a0800f81e03a0700d81a03204c0880f),(recBits% 11 0xd0ea1b43285d09a1141e832d35a4b45682ac556aa14c29752ca554a289510a1d431e43c4780b61692d0560ab15529251ca31451e63c8780cc1962e05b0b415a2b0550a91502943c8780ce198328640ba1702d8580ae1582a83606a0cc190310600b8168220420800f81e03a0700d8190260440800f),(recBits% 11 0x343a8650ba1341a82ad45a6b49562ab554aa54ba9652aa25442863c878cf116b2d45a4b41572ac554aa1492905147a0f31e43c0660cb1943205b8b61682b8568aa1522943e07b0f41e43c0670cc1942f05d0b816c2d0580ac1541b0350680cc190310600b81082003c0700d0190260480800f)]
theorem table98_0 : correct roots z98.1 d98_0 k98_0 = true := by decide +kernel
theorem single98_0 : fast roots z98.1 z98.2 d98_0 k98_0 1 = true := by decide +kernel
def q98_0 := quick z98.1 z98.2 d98_0 k98_0 2
theorem step98_0_0 : (pairRows.take 40).all q98_0 = true := by decide +kernel
theorem step98_0_1 : ((pairRows.drop 40).take 40).all q98_0 = true := by decide +kernel
theorem step98_0_2 : (((pairRows.drop 40).drop 40).take 40).all q98_0 = true := by decide +kernel
theorem step98_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q98_0 = true := by decide +kernel
theorem double98_0 : fast roots z98.1 z98.2 d98_0 k98_0 2 = true := by
  change pairRows.all q98_0 = true
  apply joinRows 40 step98_0_0
  apply joinRows 40 step98_0_1
  apply joinRows 40 step98_0_2
  exact step98_0_3
theorem checked98_0 : check roots z98.1 z98.2 d98_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table98_0 single98_0 double98_0
theorem pass98 : certify roots z98.1 z98.2 d98_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked98_0,Bool.and_self]
  · decide +kernel
theorem ready98 : ready (base roots) (OddTwo.Small.colour z98.1) z98.2 := word lab tri pass98
def z99 : ℕ × Shade := ((recBits% 11 0x3a0ea1541a810ca0230a610909092114208150212122244083105180284500921222284308510818830851092120140270360580a00d), 0)
def d99_0 : Data := ⟨![[(8, 3), (1, 7), (3, 5), (6, 1), (7, 6)], [(0, 4), (6, 8), (8, 2), (5, 5), (7, 1)], [(2, 1), (7, 2), (8, 5), (1, 6), (4, 8)], [(5, 2), (6, 4), (8, 6), (4, 5), (3, 7)]], ![[[10], [10, 129]], [[257]], [[6], [20]], [[24], [72], [24, 34]]]⟩
def k99_0 : Cache := ![(recBits% 11 0xd0ea1b43284d07a0cb4d692d15a0aad54aa852ea594a28850ea18f21e23c2780b61692d0560ab15528e518a28f41e43c4780cc1963245b8b616a2d0570ad1582a8548a814e2943d8790f01a0338660ca1902f05d0b81642c0570ac1541b0320620c01702d0440841001e03a0700d0190260480880f),(recBits% 11 0xd0ea1b42e85508a0cb4d692d1556aa954aa852ea594aa94510a1d431e43c4780b616b2d0560ab9562a8524a41471e43c4780cc194324640b816c2d45a0ae1582ac548a714c1f03d87a0f21e0340670ca1902f05d0b816c2d0590b015c2b0350680cc190310600bc110210400780e81b03404c09010),(recBits% 11 0x1a1d42e85509a1141969ad25a0ab155aaa550a614ba96512a2143a853c878cf11e13c05b0b596a2d0560ab9562aa524a394628a3cc790f119832c650c91902e05b0b515c2b0558aa1522a0538a614a1e83c8780ce1982e05b0b41602b8560aa0d81a0330600bc1702d04007c0e81c03404c0880f),(recBits% 11 0xd0ea1b42e85509a1141a82ad45a4b4155aaa552aa14ba9652aa5144a8850ea19429e43c6788b596a2b055cab154292520a28f41e43c4658ca1922e05b8b515c2b4560a814e2983c8780d01983285e0b816c2d0590ae1582a8350680cc1903005e0b8168220420800f81e03a06c0d01902604808810)]
theorem table99_0 : correct roots z99.1 d99_0 k99_0 = true := by decide +kernel
theorem single99_0 : fast roots z99.1 z99.2 d99_0 k99_0 1 = true := by decide +kernel
def q99_0 := quick z99.1 z99.2 d99_0 k99_0 2
theorem step99_0_0 : (pairRows.take 40).all q99_0 = true := by decide +kernel
theorem step99_0_1 : ((pairRows.drop 40).take 40).all q99_0 = true := by decide +kernel
theorem step99_0_2 : (((pairRows.drop 40).drop 40).take 40).all q99_0 = true := by decide +kernel
theorem step99_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q99_0 = true := by decide +kernel
theorem double99_0 : fast roots z99.1 z99.2 d99_0 k99_0 2 = true := by
  change pairRows.all q99_0 = true
  apply joinRows 40 step99_0_0
  apply joinRows 40 step99_0_1
  apply joinRows 40 step99_0_2
  exact step99_0_3
theorem checked99_0 : check roots z99.1 z99.2 d99_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table99_0 single99_0 double99_0
theorem pass99 : certify roots z99.1 z99.2 d99_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked99_0,Bool.and_self]
  · decide +kernel
theorem ready99 : ready (base roots) (OddTwo.Small.colour z99.1) z99.2 := word lab tri pass99
def batch : Palette := [z96, z97, z98, z99]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready96
  · exact ready97
  · exact ready98
  · exact ready99
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B96

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B100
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

def z100 : ℕ × Shade := ((recBits% 11 0x3a0b405408650c603b0b4408450820640a810c092220c410610c11242284488810a210318520a21402504808c0a4140250320500700d), 0)
def d100_0 : Data := ⟨![[(5, 1), (3, 5), (8, 2), (7, 6), (2, 8)], [(8, 4), (1, 1), (6, 6), (3, 7), (4, 3)], [(7, 2), (1, 4), (5, 8), (8, 7), (6, 3)], [(7, 4), (2, 5), (6, 7), (4, 2), (8, 3)]], ![[[136], [6, 136], [136, 257]], [[10], [72], [18, 72]], [[34], [96], [34, 132]], [[20], [132], [96, 132]]]⟩
def k100_0 : Cache := ![(recBits% 11 0xd0ea1b42e85508a0d4156a2d25a2b41562aa52ca554a28950ea19429e43c6784b616b2d45a0ab9562aa550a494828e5147a0f21e2330658ca16e2d85a8ae15a2b0558a915029c5307b0f41e0338660ca1902f05d0b81682c8580ae1582a83606a0d0190310600b41081f03c0700d81a0260440800f),(recBits% 11 0x343a86d0ca1342283d065a6b4968ad0558aa95429752ca554a28950ea19429e43c6784f016c2d2560ab9552a8524a414628a3cc788f0198328648c81702dc5b0b515c2b0550a814e2985287a0f21e0330650c81742e05a0b015c2b0340640c41782e05a0881082003c0740e01b03204c0900f),(recBits% 11 0x1a1d43285509a0d4156a2d35a4b45562ab554aa54ba9652aa2543a863c6784b596a2d055cab1552a8520a394628a3d0798f11e0330658c91902e05b8b415c2a8540a614a1f03d8790f01a0330650c81782e85c0b41642c0570aa0d41a0320620c01782e0440841001d03806c0d0190260480880f),(recBits% 11 0x1a1b43285d0aa1141e835055a8b4968aac556aa954a9752ca25442863c8784f016c2d65a4ac1572a8524a41451e83c8788f019832c650c91902e05b8b615c2b4558aa15029c530a50f81e83c8780d01902f05c0b41642b85606a0d0198320620bc1702d0440800f01d03806c0c8130240440800f)]
theorem table100_0 : correct roots z100.1 d100_0 k100_0 = true := by decide +kernel
theorem single100_0 : fast roots z100.1 z100.2 d100_0 k100_0 1 = true := by decide +kernel
def q100_0 := quick z100.1 z100.2 d100_0 k100_0 2
theorem step100_0_0 : (pairRows.take 40).all q100_0 = true := by decide +kernel
theorem step100_0_1 : ((pairRows.drop 40).take 40).all q100_0 = true := by decide +kernel
theorem step100_0_2 : (((pairRows.drop 40).drop 40).take 40).all q100_0 = true := by decide +kernel
theorem step100_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q100_0 = true := by decide +kernel
theorem double100_0 : fast roots z100.1 z100.2 d100_0 k100_0 2 = true := by
  change pairRows.all q100_0 = true
  apply joinRows 40 step100_0_0
  apply joinRows 40 step100_0_1
  apply joinRows 40 step100_0_2
  exact step100_0_3
theorem checked100_0 : check roots z100.1 z100.2 d100_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table100_0 single100_0 double100_0
theorem pass100 : certify roots z100.1 z100.2 d100_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked100_0,Bool.and_self]
  · decide +kernel
theorem ready100 : ready (base roots) (OddTwo.Small.colour z100.1) z100.2 := word lab tri pass100
def z101 : ℕ × Shade := ((recBits% 11 0x1d05a074043186102a03405614c2521a2240a810c09802444808810518428c49090112210308520a21282484808c1101402604a0900d816), 4)
def d101_0 : Data := ⟨![[(7, 2), (0, 8), (5, 6), (6, 7), (8, 5)], [(8, 1), (4, 3), (5, 0), (2, 2), (6, 8)], [(2, 7), (8, 2), (1, 5), (7, 1), (3, 0)], [(3, 6), (7, 5), (8, 8), (1, 3), (4, 1)]], ![[[65], [257], [36, 65]], [[68], [96]], [[10], [132], [34, 132]], [[10], [144], [10, 144]]]⟩
def k101_0 : Cache := ![(recBits% 11 0x34368650ba1542282ad45a6b49562ab554aa54c29752ca5544a8850e790f09e02d45a4b41582ac554aa14928e3d0798f11e0330658c816e2d45a0ae15a2ac548a814a1f03d87a0f21a0338650c81782e05b0b41602b85506c0d41a0330640c41782d0440841001e03a0700d8190260480880f),(recBits% 11 0x343a86d0ca1742684507a0cb4d692d0558aad552a9550a614aa94512a2143a853c6780b596a2d25a0ab15528e518a28f41e63c0658c91902e05a8b415c2ac550a91502983e07a0f01a0330640bc1742e05a0b21602b85506c0d41a0330620c01782e05a0800f81e03a06c0d0190260480800f),(recBits% 11 0x343a86d0aa1342283d055a8b4968ad0554aa55429652aa2543a8650a790f19e23c2780b59692d0560ab155292520a39451e83cc790f11e032c650c91902e05b8b515c2b4550a914e2985287b0f41e0340670cc1942f05d0b61642c0560aa0cc1903005e0b81102103e0740e01b0340480800f),(recBits% 11 0x343a85d0aa13422832d35a0ab155aaa530a5d4b294512a1d429e43c4784f016c2d65a8ab9562aa550a494828e518a28f31e43c4780cc1963245c0b716c2d0570ac1562a8540a714c2943d87a0f219c330650b816c2d0580ae1541a0330620c01782e04407c0f01d03806c0d0190260440800f)]
theorem table101_0 : correct roots z101.1 d101_0 k101_0 = true := by decide +kernel
theorem single101_0 : fast roots z101.1 z101.2 d101_0 k101_0 1 = true := by decide +kernel
def q101_0 := quick z101.1 z101.2 d101_0 k101_0 2
theorem step101_0_0 : (pairRows.take 40).all q101_0 = true := by decide +kernel
theorem step101_0_1 : ((pairRows.drop 40).take 40).all q101_0 = true := by decide +kernel
theorem step101_0_2 : (((pairRows.drop 40).drop 40).take 40).all q101_0 = true := by decide +kernel
theorem step101_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q101_0 = true := by decide +kernel
theorem double101_0 : fast roots z101.1 z101.2 d101_0 k101_0 2 = true := by
  change pairRows.all q101_0 = true
  apply joinRows 40 step101_0_0
  apply joinRows 40 step101_0_1
  apply joinRows 40 step101_0_2
  exact step101_0_3
theorem checked101_0 : check roots z101.1 z101.2 d101_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table101_0 single101_0 double101_0
theorem pass101 : certify roots z101.1 z101.2 d101_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked101_0,Bool.and_self]
  · decide +kernel
theorem ready101 : ready (base roots) (OddTwo.Small.colour z101.1) z101.2 := word lab tri pass101
def z102 : ℕ × Shade := ((recBits% 11 0xe81d0150605408808c2984a404448810920640a810c11802444408290418428c488880c4184290510a012c230440540a4140250320600b80e), 1)
def d102_0 : Data := ⟨![[(5, 6), (7, 0), (3, 3), (8, 8), (6, 7)], [(8, 7), (0, 6), (6, 0), (7, 2), (4, 3)], [(7, 8), (2, 6), (1, 0), (5, 7), (8, 4)], [(4, 0), (6, 8), (8, 6), (2, 5), (1, 2)]], ![[[40], [40, 129]], [[65], [129]], [[132], [10, 132], [33, 132]], [[18], [258]]]⟩
def k102_0 : Cache := ![(recBits% 11 0x1a1d43285d0aa1341e835055a8b4d692d0558aad5429852ea594a28850ea14f19e23c25acb49682ae558aa954290518a28f41e63c8788cc1922e05b8b616a2b8568ac1562a4540a70f81ec3c8670cc1943205e0b816c2d0590b015c2b05506a0cc190310600b81682204207c0f01d0360680c8130240440800f),(recBits% 11 0x343a86d0ca17426845075a4b45682ac554aa55429852ca554a28950e790f19e13c05b0b59692d0560ab9552a8520a28f31e43c4780cc196328648c81702d85a8b415c2b4560ab1542a4540a50f61e83c0670cc1942e85c0b61682c0570aa0d81a8340660c41782d0420800f81e03a0700d8190260480880f),(recBits% 11 0x1a1b42e85508a0f41a82ad45a6b4968aac556aa954a9752ca2543a863c8788f09e02d65a8b49682b055cab154292520a394628a3c8788f0198328648b816c2d0570ab1542a4530a50f81ec3d0780d01983205e0ba16c2c8580ae1582a8360660c81883005e0b8168220420780e81c0360480800f),(recBits% 11 0xd0ba1542684506a0ab5169ad25a2ab1552a9550a614b295528a254428750ca14f21e23c05b0b596a2d0560ab154292520a39451e83cc790f119832c650c816c2d45a0ad1582ac550a915029c5307c0f61e4340660ca1742e0590ae1581a8340660c81802f05c0b41001f03c0740d8190240440800f)]
theorem table102_0 : correct roots z102.1 d102_0 k102_0 = true := by decide +kernel
theorem single102_0 : fast roots z102.1 z102.2 d102_0 k102_0 1 = true := by decide +kernel
def q102_0 := quick z102.1 z102.2 d102_0 k102_0 2
theorem step102_0_0 : (pairRows.take 40).all q102_0 = true := by decide +kernel
theorem step102_0_1 : ((pairRows.drop 40).take 40).all q102_0 = true := by decide +kernel
theorem step102_0_2 : (((pairRows.drop 40).drop 40).take 40).all q102_0 = true := by decide +kernel
theorem step102_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q102_0 = true := by decide +kernel
theorem double102_0 : fast roots z102.1 z102.2 d102_0 k102_0 2 = true := by
  change pairRows.all q102_0 = true
  apply joinRows 40 step102_0_0
  apply joinRows 40 step102_0_1
  apply joinRows 40 step102_0_2
  exact step102_0_3
theorem checked102_0 : check roots z102.1 z102.2 d102_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table102_0 single102_0 double102_0
theorem pass102 : certify roots z102.1 z102.2 d102_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked102_0,Bool.and_self]
  · decide +kernel
theorem ready102 : ready (base roots) (OddTwo.Small.colour z102.1) z102.2 := word lab tri pass102
def z103 : ℕ × Shade := ((recBits% 11 0x3a0b40d438630c2054086149092021040a810c11802404488891020a304600a2122210310610c01202302904c0940d8160280380680c), 0)
def d103_0 : Data := ⟨![[(0, 8), (5, 7), (8, 1), (6, 3), (2, 6)], [(7, 2), (8, 7), (2, 4), (3, 8), (6, 6)], [(4, 6), (1, 3), (7, 7), (5, 8), (8, 2)], [(3, 5), (1, 6), (4, 2), (8, 4), (7, 8)]], ![[[33], [68], [33, 68]], [[68], [10, 68]], [[48]], [[10], [144], [258]]]⟩
def k103_0 : Cache := ![(recBits% 11 0x343a86d0ba15426845065a8b4d692d15a0ab155aaa552aa14ba95528a2543a863c8788f016c2d25a0ab15429251ca30f41e43c0660cb1943205b8b61682b8568ac1542a45407c0f61e83c0670cc1943205e0ba16c2d0590b015c2b03606a0d0198320600bc1702104007c0e01b03404c09011),(recBits% 11 0x1a1d4368650aa1342283d055a8b4d692d1558aa954a9852ea5544a8850ea18f19e23c2780b51692d055caa14828e5187a0f31e43c4780cc1923205c0b716a2b8568ac1562a8548a814e2985287c0f41e0340670ca1902f05d0b816c2d0590b01582a8360680cc1782e05a0880f81e03a0700d0190260480880f),(recBits% 11 0x686d0ca1542283d06a0ab5169ad1558aad54aa8530a5d4aa94512a21429e43c4784f016c2d65a8b49682b055caa95429051ca31451e83c8660ca1923205b0b51682b8560aa15229c530a50f81ec3c8680ce1983285e0ba1702c8580ae1581a8340640c41802f05c0881001e03a0700d81a03204c0900f),(recBits% 11 0xd0ea1942683d06a0ab4d68aab554aa54ba9652aa514428750ca14f21e33c4784b616b2d45a4ac1572ac554aa149290518a28f41e63c4780cc1943245c0b716a2d0570ad1582a8548a814e2985287c0f61e4340670ca1902f05d0b41642b05506c0d41883005e0841001e03a0700d81a0260480880f)]
theorem table103_0 : correct roots z103.1 d103_0 k103_0 = true := by decide +kernel
theorem single103_0 : fast roots z103.1 z103.2 d103_0 k103_0 1 = true := by decide +kernel
def q103_0 := quick z103.1 z103.2 d103_0 k103_0 2
theorem step103_0_0 : (pairRows.take 40).all q103_0 = true := by decide +kernel
theorem step103_0_1 : ((pairRows.drop 40).take 40).all q103_0 = true := by decide +kernel
theorem step103_0_2 : (((pairRows.drop 40).drop 40).take 40).all q103_0 = true := by decide +kernel
theorem step103_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q103_0 = true := by decide +kernel
theorem double103_0 : fast roots z103.1 z103.2 d103_0 k103_0 2 = true := by
  change pairRows.all q103_0 = true
  apply joinRows 40 step103_0_0
  apply joinRows 40 step103_0_1
  apply joinRows 40 step103_0_2
  exact step103_0_3
theorem checked103_0 : check roots z103.1 z103.2 d103_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table103_0 single103_0 double103_0
theorem pass103 : certify roots z103.1 z103.2 d103_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked103_0,Bool.and_self]
  · decide +kernel
theorem ready103 : ready (base roots) (OddTwo.Small.colour z103.1) z103.2 := word lab tri pass103
def batch : Palette := [z100, z101, z102, z103]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready100
  · exact ready101
  · exact ready102
  · exact ready103
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B100

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B104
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

def z104 : ℕ × Shade := ((recBits% 11 0xd438630c20540980cc2984b0848290111221426810c1181242448610a21402404488810a180290510a01282404608a098128240320580a00f), 6)
def d104_0 : Data := ⟨![[(1, 4), (7, 5), (0, 3), (6, 1), (8, 2)], [(8, 7), (1, 1), (7, 2), (3, 4), (4, 0)], [(5, 8), (4, 2), (8, 1), (7, 4), (6, 5)], [(6, 3), (8, 5), (5, 7), (3, 8), (2, 0)]], ![[[129], [257], [6, 129]], [[10], [24]], [[48]], [[40], [40, 65], [40, 68]]]⟩
def k104_0 : Cache := ![(recBits% 11 0x686d0ca17422832d45a6b41562ab554aa14c29752ca5144a853c8788f09e02d45a4b41582ac554a494628a3d0798f21e2330658ca1902e05b0b51682b8568ab1502985287c0f41e43c0680ce198328640bc1742e0590b01582a83606a0d0198310600b81682104007c0e81c03204c09010),(recBits% 11 0x343a86d0ca1341e832d35a2b41562a9550a614ba95528a25442853c878cf11e13c05b0b49682b0558aa95429051ca31451e43c4780cc194324640b816e2d85a0ae15a2b0550a91502985287a0f019c330650ba1702d0580ae1582a8340640c41782e0440840f01d03806c0d0190260480880f),(recBits% 11 0x1a1d43685d0aa1341a82ad45a4b41562aa552aa14c29652aa25432853c6788f096b2d45a0ab1552a8520a394628a3d0790cb1943245c0b716a2b8568ac1562a4540a70f81ec3c0680ce1983205d0b81682c8580ae1541b0350680cc190310600bc1702d0440841001e03806c0d01902604808810),(recBits% 11 0xd0ea1b43285509a1141e82ad45a6b4968aac554aa55429652aa5144a8850ea19429e43c6784b616a2d255cab15529051ca30f41e63c4780cc1902dc5a8b415c2b4558a91502985287c0f41e43c0670ca1902f05d0b81682c8580ae1582a8340660c81882e05a0841001f03c0700d8190260440800f)]
theorem table104_0 : correct roots z104.1 d104_0 k104_0 = true := by decide +kernel
theorem single104_0 : fast roots z104.1 z104.2 d104_0 k104_0 1 = true := by decide +kernel
def q104_0 := quick z104.1 z104.2 d104_0 k104_0 2
theorem step104_0_0 : (pairRows.take 40).all q104_0 = true := by decide +kernel
theorem step104_0_1 : ((pairRows.drop 40).take 40).all q104_0 = true := by decide +kernel
theorem step104_0_2 : (((pairRows.drop 40).drop 40).take 40).all q104_0 = true := by decide +kernel
theorem step104_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q104_0 = true := by decide +kernel
theorem double104_0 : fast roots z104.1 z104.2 d104_0 k104_0 2 = true := by
  change pairRows.all q104_0 = true
  apply joinRows 40 step104_0_0
  apply joinRows 40 step104_0_1
  apply joinRows 40 step104_0_2
  exact step104_0_3
theorem checked104_0 : check roots z104.1 z104.2 d104_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table104_0 single104_0 double104_0
theorem pass104 : certify roots z104.1 z104.2 d104_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked104_0,Bool.and_self]
  · decide +kernel
theorem ready104 : ready (base roots) (OddTwo.Small.colour z104.1) z104.2 := word lab tri pass104
def z105 : ℕ × Shade := ((recBits% 11 0x3a0aa15418630c204c07614c2584241444881099823004448290418628850890112220430851081802504808c0ac1281a0320580a00c), 2)
def d105_0 : Data := ⟨![[(7, 1), (2, 7), (1, 0), (8, 5), (6, 4)], [(3, 4), (7, 6), (6, 8), (8, 7), (4, 3)], [(8, 0), (6, 1), (1, 4), (7, 3), (4, 7)], [(5, 0), (8, 1), (3, 7), (2, 4), (0, 6)]], ![[], [], [], [[33], [36], [40]]]⟩
def k105_0 : Cache := ![(recBits% 11 0x68750ba1542683d06a0ab5169ad25a2ab1552a9530a5d4b289510a18f11e13c05acb49682ae558aa14828e518a28f41e63c8788f019832c650c91902e05b8b615c2b4558aa1522a0538a50f81ec3d0790d019c3205e0b61682c0570ac1541b0350660c81883005e0b8168220420780e81b03204c09010),(recBits% 11 0x1a1d43285d0aa1341a82ad35a4b41562ab554a614ba94512a2143a853c878cf09e02d85acb49582ae554aa14828c514798f11e0330658ca1702dc5b0b51682b4560ab1542a4538a614a1ec3d0790ce198328640ba1702d85a0b015c2b03606a0cc1883005e0b8110210400780e81c0360680c8130240440800f),(recBits% 11 0x1a1d43685d09a1141e832d25a2b41562aa552aa14c29652aa5144a8750c790f19e23c05b0b596a2b055cab15429251ca28f31e43c4780cc196328648c81702dc5b0b415c2ac550a814e2985287b0f41e0338660ca1742d85a0b01582a83606a0cc190310600bc1702d0440840f81e03a0700d81a03204c0900f),(recBits% 11 0x68750da1942a84507a0ab5169ad25a2b41562ab552aa14c29652aa514428750c790f19e23c25b0b59692b0558aa95429051ca31451e83cc790f11963245c0b615c2b4560ab1502983e07b0f01a0330650bc1742e05b0b415c2b05506c0d4198320600b81682003e0780d81a0320480880f)]
theorem table105_0 : correct roots z105.1 d105_0 k105_0 = true := by decide +kernel
theorem single105_0 : fast roots z105.1 z105.2 d105_0 k105_0 1 = true := by decide +kernel
def q105_0 := quick z105.1 z105.2 d105_0 k105_0 2
theorem step105_0_0 : (pairRows.take 40).all q105_0 = true := by decide +kernel
theorem step105_0_1 : ((pairRows.drop 40).take 40).all q105_0 = true := by decide +kernel
theorem step105_0_2 : (((pairRows.drop 40).drop 40).take 40).all q105_0 = true := by decide +kernel
theorem step105_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q105_0 = true := by decide +kernel
theorem double105_0 : fast roots z105.1 z105.2 d105_0 k105_0 2 = true := by
  change pairRows.all q105_0 = true
  apply joinRows 40 step105_0_0
  apply joinRows 40 step105_0_1
  apply joinRows 40 step105_0_2
  exact step105_0_3
theorem checked105_0 : check roots z105.1 z105.2 d105_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table105_0 single105_0 double105_0
theorem pass105 : certify roots z105.1 z105.2 d105_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked105_0,Bool.and_self]
  · decide +kernel
theorem ready105 : ready (base roots) (OddTwo.Small.colour z105.1) z105.2 := word lab tri pass105
def z106 : ℕ × Shade := ((recBits% 11 0x1a835021940b80ac298424248288910a2042281502181246448888c31442844808a10c214420610a41442804808c1101201903005c0700d), 2)
def d106_0 : Data := ⟨![[(3, 3), (4, 0), (7, 4), (5, 5), (8, 7)], [(6, 7), (8, 1), (3, 5), (4, 4), (5, 3)], [(6, 4), (7, 1), (1, 7), (2, 0), (8, 5)], [(8, 6), (6, 1), (7, 8), (0, 4), (2, 5)]], ![[[136], [17, 136], [48, 136]], [], [], [[5], [68], [68, 129]]]⟩
def k106_0 : Cache := ![(recBits% 11 0x34368650ba1542283d06a0ab5169ad0556aa54c29752aa5144a8850c790f11e13c05b0b596a2d2560ab9562aa550a494828e5147a0f21e0330650c91702d85a8b415c2ac550a714c2943e07b0f419c330640bc1742e05a0b215c2a83606a0d01883005e0b81102104007c0e81c0360680c8130240440800f),(recBits% 11 0x68750da1942a84d08a0f4156a2d25a2b41562ab552a614ba9652aa514428750ca14f19e23c25b0b59692b055cab155292520a39461e43c4780cb1923205b8b61682b0558aa15029c5307c0f21e0340660ca1782e05a0b21582a83606a0cc190310600b41082003e0780e81c0360680c8130240440800f),(recBits% 11 0x1a1b42e85508a0f41a82ad45a6b49682ac556aa14c296528a254428750a790f19e23c25b0b596a2d2560ab15529251ca30f41e63c8788f019832c650c91902e05b0b415c2b4558a91502985287c0f61e83c8780d01943205e0ba1682c0570ac1541b0330640c41802f05a0880f81e03a06c0d0190260480800f),(recBits% 11 0x343a86d0ba1341e832d45a6b45562ab552aa14ba95528a25432853c878cf11e02d85acb41572ac524a39451e83cc788f019832c650c916e2d85a0ae1582ac550a914e2985287c0f61e83c8780ce198328640bc1742e05a0ae1582a83606a0d0198320620bc1682104007c0f01a03204c08810)]
theorem table106_0 : correct roots z106.1 d106_0 k106_0 = true := by decide +kernel
theorem single106_0 : fast roots z106.1 z106.2 d106_0 k106_0 1 = true := by decide +kernel
def q106_0 := quick z106.1 z106.2 d106_0 k106_0 2
theorem step106_0_0 : (pairRows.take 40).all q106_0 = true := by decide +kernel
theorem step106_0_1 : ((pairRows.drop 40).take 40).all q106_0 = true := by decide +kernel
theorem step106_0_2 : (((pairRows.drop 40).drop 40).take 40).all q106_0 = true := by decide +kernel
theorem step106_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q106_0 = true := by decide +kernel
theorem double106_0 : fast roots z106.1 z106.2 d106_0 k106_0 2 = true := by
  change pairRows.all q106_0 = true
  apply joinRows 40 step106_0_0
  apply joinRows 40 step106_0_1
  apply joinRows 40 step106_0_2
  exact step106_0_3
theorem checked106_0 : check roots z106.1 z106.2 d106_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table106_0 single106_0 double106_0
theorem pass106 : certify roots z106.1 z106.2 d106_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked106_0,Bool.and_self]
  · decide +kernel
theorem ready106 : ready (base roots) (OddTwo.Small.colour z106.1) z106.2 := word lab tri pass106
def z107 : ℕ × Shade := ((recBits% 11 0x74168086502a04c05614c25842434428810320530248c881061823005009212221c310610a21282202904c0941201b02c0500680c), 2)
def d107_0 : Data := ⟨![[(6, 5), (8, 3), (7, 1), (2, 7), (5, 4)], [(6, 3), (3, 5), (8, 7), (7, 4), (1, 1)], [(0, 0), (4, 5), (8, 1), (6, 6), (5, 7)], [(8, 8), (4, 7), (1, 5), (2, 3), (3, 0)]], ![[[68], [48, 68]], [[136], [136, 258]], [[17], [17, 36]], [[6], [6, 9], [6, 24]]]⟩
def k107_0 : Cache := ![(recBits% 11 0x1a1d4368650aa1342283d055a8b4d68ad0558aad5429852aa5144a8850ca14f19e23c25b0b596a2d2560aa94828e518798f21e032c648c816c2d45a0ad1582ac550a814e2985287c0f61e83c8780d0198328640ba1702d85a0b21602b05506c0d41a0330640c41782e05a0881001f03c0740d81a0260480880f),(recBits% 11 0x1a1b42e85509a1141a82ad45a4b45682ac554a614b295528a2543a8650a790f19e23c25b0b596a2ae558aa94928e5187a0f31e43c4658ca1902e05b8b616a2d0568ac1562a8548a814e2985287c0f61e83c0680ce198328640b816c2d0580ae1582a8350680c81883005a0841001f03c0740e01b03204808810),(recBits% 11 0x343a85d0aa13422832d45a6b49682ac556aa954aa8530a5d4b295512a1d431e23c2780b616a2d25a0ac1552a8524a39461e63c8780cb1923205b0b51682b4560ab15029c5307c0f41e0340670cc1902f05d0b81682c85806c0d41a0330640c01782e0440841001f03c0740e01b02604808810),(recBits% 11 0x343a86d0ba1342283d065a8b4d692aa552aa14b295528a254428750ca14f21e33c4784f016b2d45a4ac1562aa550a494828e518a28f41e43c0658ca1923205c0b616a2d0568ab1542a4540a714c1ec3d0780d01983205e0ba1682c8580ae1541a8330640c01782d04407c0e81a03204c0800f)]
theorem table107_0 : correct roots z107.1 d107_0 k107_0 = true := by decide +kernel
theorem single107_0 : fast roots z107.1 z107.2 d107_0 k107_0 1 = true := by decide +kernel
def q107_0 := quick z107.1 z107.2 d107_0 k107_0 2
theorem step107_0_0 : (pairRows.take 40).all q107_0 = true := by decide +kernel
theorem step107_0_1 : ((pairRows.drop 40).take 40).all q107_0 = true := by decide +kernel
theorem step107_0_2 : (((pairRows.drop 40).drop 40).take 40).all q107_0 = true := by decide +kernel
theorem step107_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q107_0 = true := by decide +kernel
theorem double107_0 : fast roots z107.1 z107.2 d107_0 k107_0 2 = true := by
  change pairRows.all q107_0 = true
  apply joinRows 40 step107_0_0
  apply joinRows 40 step107_0_1
  apply joinRows 40 step107_0_2
  exact step107_0_3
theorem checked107_0 : check roots z107.1 z107.2 d107_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table107_0 single107_0 double107_0
theorem pass107 : certify roots z107.1 z107.2 d107_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked107_0,Bool.and_self]
  · decide +kernel
theorem ready107 : ready (base roots) (OddTwo.Small.colour z107.1) z107.2 := word lab tri pass107
def batch : Palette := [z104, z105, z106, z107]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready104
  · exact ready105
  · exact ready106
  · exact ready107
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B104

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B108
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

def z108 : ℕ × Shade := ((recBits% 11 0x741c3286302a03405808c2121241444844c11813004849011220a30049090112218428620c2180288500941202302b04c0900d01903005c0680c), 4)
def d108_0 : Data := ⟨![[(6, 6), (1, 0), (0, 1), (8, 5), (7, 3)], [(5, 3), (6, 5), (1, 6), (4, 2), (8, 1)], [(8, 2), (3, 1), (6, 8), (7, 7), (2, 0)], [(4, 8), (3, 2), (8, 3), (2, 1), (7, 5)]], ![[[3], [129]], [[18], [34], [48]], [[132], [10, 132], [72, 132]], [[20], [132], [9, 20]]]⟩
def k108_0 : Cache := ![(recBits% 11 0xd0ea1942a84d06a0ab4d692d1556aa954aa852ea594aa94510a14f21e33c4784b596a2d2560ab9562aa524a41461e83cc788f019832c650c81702d85a8b415c2b4560aa1522a05307c0f61e83c8780ce198328640bc1702d0590b01582a83606a0d01903105c0b4110210400780e81c0340640900f),(recBits% 11 0x1a1b42e85508a0f41a82ad45a2b41562ab554aa55429852ca554a289510a1d432853c878cf116c2d65a8ac1572ac550a494728a3c8788cc196328648b816e2d8570ab1522a05307c0f41e43c0680cc1942f05a0b215c2b05506c0d4198320620c01782d0440840f81e03a0700d81a03204c09010),(recBits% 11 0x68750da1942e84d07a0cb51692d15a0ab1552a852ca5543a8650a790f09e02d85acb41572aa550a494828c3d0798f21e032c650c816e2d85a8b415c2b4560ab1522a0538a614a1f03d0780ce198328640bc1742e05b0b41642c0570ac1541b0350640c41802f05a0800f81e0380680c8130240440800f),(recBits% 11 0x1a1d43685d0aa13422835055a6b4968aab554aa14b294510a1d432853c878cf11e13c05b0b59682b0558aa954292520a39451e83c8788cc196328640b616a2d0570ad1582a8548a814e2985287c0f61e8340650ba1702d8590b015c2b03606a0d01802f05a0881001f03c0740d81a0260480800f)]
theorem table108_0 : correct roots z108.1 d108_0 k108_0 = true := by decide +kernel
theorem single108_0 : fast roots z108.1 z108.2 d108_0 k108_0 1 = true := by decide +kernel
def q108_0 := quick z108.1 z108.2 d108_0 k108_0 2
theorem step108_0_0 : (pairRows.take 40).all q108_0 = true := by decide +kernel
theorem step108_0_1 : ((pairRows.drop 40).take 40).all q108_0 = true := by decide +kernel
theorem step108_0_2 : (((pairRows.drop 40).drop 40).take 40).all q108_0 = true := by decide +kernel
theorem step108_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q108_0 = true := by decide +kernel
theorem double108_0 : fast roots z108.1 z108.2 d108_0 k108_0 2 = true := by
  change pairRows.all q108_0 = true
  apply joinRows 40 step108_0_0
  apply joinRows 40 step108_0_1
  apply joinRows 40 step108_0_2
  exact step108_0_3
theorem checked108_0 : check roots z108.1 z108.2 d108_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table108_0 single108_0 double108_0
theorem pass108 : certify roots z108.1 z108.2 d108_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked108_0,Bool.and_self]
  · decide +kernel
theorem ready108 : ready (base roots) (OddTwo.Small.colour z108.1) z108.2 := word lab tri pass108
def z109 : ℕ × Shade := ((recBits% 11 0x1d0350aa0d408630c20530b484905112124228410218230044888905208304600a21422284488810c180290450540a01381802c0500700d), 0)
def d109_0 : Data := ⟨![[(7, 3), (8, 6), (2, 8), (4, 5), (6, 2)], [(8, 1), (1, 3), (3, 2), (6, 4), (5, 8)], [(1, 2), (3, 7), (8, 5), (6, 1), (4, 8)], [(8, 8), (0, 7), (7, 5), (5, 1), (2, 2)]], ![[[68], [144], [48, 68]], [[258], [9, 258], [40, 258]], [[10], [24], [24, 258]], [[5], [129], [132]]]⟩
def k109_0 : Cache := ![(recBits% 11 0x343a86d0ca1542684507a0ab51692ac556aa954a9852ea5544a8850ea18f11e13c05acb51692d055caa14828e5187a0f21e2330658ca1902e05b8b51682b8568ac1562a8548a814e2985287c0f41e43c0680ca1902f05c0b61682b8560aa0d81a0330640c41802e05a0881081f03c0740d0190260480880f),(recBits% 11 0xd0ea1942684507a0cb5169ad25a2b41562a9550a614ba9652aa5144a8850ea18f11e13c05b0b49682b0558aa95429251ca28f31e43c0658c91902dc5b0b51682b4560aa14e2985287c0f61e4340660ca1902f05d0b81682c8580ac1541b0350640c01702d0440841001d03806c0d0190260480880f),(recBits% 11 0x68750da1742684506a0ab4d692d15a0ab155aaa550a614ba96528a2543a8650a790f09e02d85a8b41582ac554aa14928e518a28f31e43c4780cc196328640b816e2d85a8b415c2b4560a915029c530a50f41e0338660ca1902e85c0b61602b85606c0d41802f05a0881001f03a0700d01902604808810),(recBits% 11 0x1a1d4368650ba1342283ad45a6b45682ac556aa554297528a25429e43c2780b616b2d45a4b41572ac554aa14929051ca28f41e43c4780cc194324640b616a2d0570ac1542a4538a50f81e83c8780ce198328640bc1742e05b0b41602b85506c0d4198320620c01782003e0780e0190260480880f)]
theorem table109_0 : correct roots z109.1 d109_0 k109_0 = true := by decide +kernel
theorem single109_0 : fast roots z109.1 z109.2 d109_0 k109_0 1 = true := by decide +kernel
def q109_0 := quick z109.1 z109.2 d109_0 k109_0 2
theorem step109_0_0 : (pairRows.take 40).all q109_0 = true := by decide +kernel
theorem step109_0_1 : ((pairRows.drop 40).take 40).all q109_0 = true := by decide +kernel
theorem step109_0_2 : (((pairRows.drop 40).drop 40).take 40).all q109_0 = true := by decide +kernel
theorem step109_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q109_0 = true := by decide +kernel
theorem double109_0 : fast roots z109.1 z109.2 d109_0 k109_0 2 = true := by
  change pairRows.all q109_0 = true
  apply joinRows 40 step109_0_0
  apply joinRows 40 step109_0_1
  apply joinRows 40 step109_0_2
  exact step109_0_3
theorem checked109_0 : check roots z109.1 z109.2 d109_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table109_0 single109_0 double109_0
theorem pass109 : certify roots z109.1 z109.2 d109_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked109_0,Bool.and_self]
  · decide +kernel
theorem ready109 : ready (base roots) (OddTwo.Small.colour z109.1) z109.2 := word lab tri pass109
def z110 : ℕ × Shade := ((recBits% 11 0x3a0b40e80a810ca18405614c252122144081c91911220418608c01442844808a10c210310610c0144258290480680c81802c0540680c), 0)
def d110_0 : Data := ⟨![[(7, 1), (3, 4), (8, 6), (1, 5), (6, 7)], [(4, 5), (8, 3), (2, 4), (5, 8), (7, 2)], [(1, 1), (6, 5), (4, 6), (8, 8), (5, 2)], [(7, 5), (2, 8), (0, 7), (6, 2), (8, 4)]], ![[], [[20], [48], [144]], [[18], [18, 33]], [[65], [129], [257]]]⟩
def k110_0 : Cache := ![(recBits% 11 0x1a1d42e85509a1141a82ad45a6b49562ab554a614ba9652aa254428750c78cf11e13c05acb51682ae558aa95429051ca28f41e63c8788f019832c640b816e2d85a8ae1582a8548a714c2943d87a0f01a0338660ca1902f05c0b61682c8580ae1582a8360680c81883005e0800f81e03a0700d0190260440800f),(recBits% 11 0x68750da1942a84507a0ab4d68aab554aa14ba95528a1d432853c8788f09e02d85a8b49682b055caa149290518a28f41e4330650c91902e05a8b415c2ac550a914e2983e07b0f41e4338650bc1702d8590b015c2b0350680cc190310600bc1702d0440840f81e03a0700d0190260480880f),(recBits% 11 0xd0ea1942e83d06a0ab5169ad15a0ab155aaa552aa14c29752ca554a28950ea19429e33c4780b616a2d0560ab9562a8524a414728a3cc788f0196324640b716c2d4568ac1562a0538a50f81ec3c8780ce1943205e0b61642c0560aa0d41a0330620c01782e0440841001f03a0700d01902604808810),(recBits% 11 0x1a1b43285d0aa0d41569ad25a2ab155aaa552a614ba96512a20f21e23c2780b616a2d0560ab15428c5147a0f31e43c4780cc196328648c81702dc5b0b415a2b0558aa1522a05307c0f61e43c0680cc1902f05d0b81682c8580ac1541b0340660c81883005c0b41102103c0740e0190260480800f)]
theorem table110_0 : correct roots z110.1 d110_0 k110_0 = true := by decide +kernel
theorem single110_0 : fast roots z110.1 z110.2 d110_0 k110_0 1 = true := by decide +kernel
def q110_0 := quick z110.1 z110.2 d110_0 k110_0 2
theorem step110_0_0 : (pairRows.take 40).all q110_0 = true := by decide +kernel
theorem step110_0_1 : ((pairRows.drop 40).take 40).all q110_0 = true := by decide +kernel
theorem step110_0_2 : (((pairRows.drop 40).drop 40).take 40).all q110_0 = true := by decide +kernel
theorem step110_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q110_0 = true := by decide +kernel
theorem double110_0 : fast roots z110.1 z110.2 d110_0 k110_0 2 = true := by
  change pairRows.all q110_0 = true
  apply joinRows 40 step110_0_0
  apply joinRows 40 step110_0_1
  apply joinRows 40 step110_0_2
  exact step110_0_3
theorem checked110_0 : check roots z110.1 z110.2 d110_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table110_0 single110_0 double110_0
theorem pass110 : certify roots z110.1 z110.2 d110_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked110_0,Bool.and_self]
  · decide +kernel
theorem ready110 : ready (base roots) (OddTwo.Small.colour z110.1) z110.2 := word lab tri pass110
def z111 : ℕ × Shade := ((recBits% 11 0xe82d03506a043281301a02c0461088910a20426814c11802424488891020e308608c01462444808a108188300510961181482802c0540700c), 2)
def d111_0 : Data := ⟨![[(2, 5), (8, 0), (3, 1), (6, 6), (1, 7)], [(3, 6), (7, 3), (8, 5), (5, 0), (4, 1)], [(7, 4), (4, 6), (6, 0), (8, 8), (2, 1)], [(8, 1), (0, 3), (1, 6), (7, 5), (6, 4)]], ![[[6], [68], [9, 68]], [[24], [144], [24, 36]], [[132], [144]], [[3]]]⟩
def k111_0 : Cache := ![(recBits% 11 0x1a1b43285508a0f4156a2d35a4b4155aa9550a614ba9652aa254428750ca14f21e23c25b0b49682ac554a494728c514798f21e23c0660cb1923205c0b716c2d4568ac1562a8548a814c2943e07b0f21a0338660ca1742e05b0b41642c0570ac1541a8330640c41802d0420800e81b03404808810),(recBits% 11 0x68750da1742a84d08a0d415692d0558aad5529852ea594a289510a1d429e43c2780b616b2d45a4ac1572ac554aa14929051ca31451e43c4780cc1943245c0b61682b8560ab15429c530a50f61e4338660ca1902e85c0b61682c0570ac1541b0350680c41782e0440800f81e03a0700d81a0260480800f),(recBits% 11 0x343a8650ba1542683d06a0ab5169aac556aa954a9652aa254428750c790f19e13c05b0b59692d055caa954292518a28f41e63c8780cc194324640b716c2d45a0ae15a2b0558a814e2985287c0f61e83c0670cc1902f05c0b41642c05706c0d41a0330640c41802e05a0840f81e03806c0c8130240440800f),(recBits% 11 0x343a86d0ba1342283ad45a4b45682ac554aa55429852ca554a28950ea14f11e13c05acb51692d055cab1552a8520a39451e83cc790f11e0330658ca1923205c0b716c2d0568ab1542a4540a70f81e83c8780d019c330650c81782e85b0b41602b85506c0d4190310600bc1682204207c0f01d0380640980f)]
theorem table111_0 : correct roots z111.1 d111_0 k111_0 = true := by decide +kernel
theorem single111_0 : fast roots z111.1 z111.2 d111_0 k111_0 1 = true := by decide +kernel
def q111_0 := quick z111.1 z111.2 d111_0 k111_0 2
theorem step111_0_0 : (pairRows.take 40).all q111_0 = true := by decide +kernel
theorem step111_0_1 : ((pairRows.drop 40).take 40).all q111_0 = true := by decide +kernel
theorem step111_0_2 : (((pairRows.drop 40).drop 40).take 40).all q111_0 = true := by decide +kernel
theorem step111_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q111_0 = true := by decide +kernel
theorem double111_0 : fast roots z111.1 z111.2 d111_0 k111_0 2 = true := by
  change pairRows.all q111_0 = true
  apply joinRows 40 step111_0_0
  apply joinRows 40 step111_0_1
  apply joinRows 40 step111_0_2
  exact step111_0_3
theorem checked111_0 : check roots z111.1 z111.2 d111_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table111_0 single111_0 double111_0
theorem pass111 : certify roots z111.1 z111.2 d111_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked111_0,Bool.and_self]
  · decide +kernel
theorem ready111 : ready (base roots) (OddTwo.Small.colour z111.1) z111.2 := word lab tri pass111
def batch : Palette := [z108, z109, z110, z111]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready108
  · exact ready109
  · exact ready110
  · exact ready111
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B108
