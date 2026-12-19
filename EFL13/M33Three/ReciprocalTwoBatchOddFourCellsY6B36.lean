module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6.B36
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

def z36 : ℕ × Shade := ((recBits% 11 0x384e9152198530204302602c0140221440838c1940212414820a212424443085108188308600a2124240470600ac1281a0320600b014), 8)
def d36_0 : Data := ⟨![[(6, 5), (5, 3), (8, 2), (0, 6), (4, 4)], [(5, 2), (8, 3), (7, 6), (6, 4), (3, 5)], [(2, 3), (7, 5), (8, 4), (1, 6), (3, 0)], [(1, 5), (4, 6), (0, 1), (8, 7), (7, 2)]], ![[[65], [20, 65]], [[40], [136], [66, 136]], [[136], [136, 258]], [[258], [20, 258], [144, 258]]]⟩
def k36_0 : Cache := ![(recBits% 11 0xd0ea1b42e85509a0d415e23c3784f0592323644c8169ad25a2b41562ab554aa0f21e33c464cc91912b055cab15529c534a594928e32c650c81702d85a0ae15a2b0550a914e2943d87a0f21e0338650c81742e05a0ae1582a84007e0f81e83c06c0d41a0330640c41702d0440841001f03c0740d81a),(recBits% 11 0x343a86d0ca1542684507a0af11e0bc0648c8d90ad45a6b45682ab550790f11e1328648c89902b0558aa95429c530a594928e514650c91702dc5a8ae15a2b0558a915029c5307b0f41e43c0680ce1983285e0ba1702d0590b015c2b05507e0f81e83c06a0d0198320600bc170220420800f81e03806c0d019),(recBits% 11 0x68750ba1542283505788f0de13c0648c8d913205a6b49682ab554790f19e23c2780ca193324644c81572ac554a714c296528a494828e518658c91902e05b0b51582ac550a915029c530a50f61e83c8780d019c330650bc1702d8590b015c2b05507e0f81e8340660c81802f05c0b41102003e0740e01b),(recBits% 11 0x343a85d09a0d415e13c1780c8d90b205a6b49682ab554aa5541e43c6788f09e032864cc81582ae558aa95429a530a5949290518a28cc196328648c81702dc5b0b415c2b4560ab1522985287c0f41e0338660c81782e85c0b21602a84007e0f41e03606a0d01983005c0b41102003e0740e01a)]
theorem table36_0 : correct roots z36.1 d36_0 k36_0 = true := by decide +kernel
theorem single36_0 : fast roots z36.1 z36.2 d36_0 k36_0 1 = true := by decide +kernel
def q36_0 := quick z36.1 z36.2 d36_0 k36_0 2
theorem step36_0_0 : (pairRows.take 40).all q36_0 = true := by decide +kernel
theorem step36_0_1 : ((pairRows.drop 40).take 40).all q36_0 = true := by decide +kernel
theorem step36_0_2 : (((pairRows.drop 40).drop 40).take 40).all q36_0 = true := by decide +kernel
theorem step36_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q36_0 = true := by decide +kernel
theorem double36_0 : fast roots z36.1 z36.2 d36_0 k36_0 2 = true := by
  change pairRows.all q36_0 = true
  apply joinRows 40 step36_0_0
  apply joinRows 40 step36_0_1
  apply joinRows 40 step36_0_2
  exact step36_0_3
theorem checked36_0 : check roots z36.1 z36.2 d36_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table36_0 single36_0 double36_0
theorem pass36 : certify roots z36.1 z36.2 d36_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked36_0,Bool.and_self]
  · decide +kernel
theorem ready36 : ready (base roots) (OddTwo.Small.colour z36.1) z36.2 := word lab tri pass36
def z37 : ℕ × Shade := ((recBits% 11 0xe11c2148a90cc1816a0940a804849051120e418604c0142222420831052082804988a10c214310600a01282484808a110190310600a413816), 4)
def d37_0 : Data := ⟨![[(0, 1), (7, 2), (3, 3), (2, 5), (1, 6)], [(7, 8), (0, 2), (5, 0), (8, 5), (1, 3)], [(4, 0), (8, 7), (6, 8), (5, 5), (7, 1)], [(2, 6), (4, 8), (8, 1), (3, 0), (6, 5)]], ![[[10], [10, 20]], [[257], [258], [33, 258]], [[160], [192]], [[20], [24], [20, 192]]]⟩
def k37_0 : Cache := ![(recBits% 11 0x686d0ca1742a84d08a0f419e23c3784f0192323644c8169ad25a0ab155aa83c878cf09e032864cc9191320560ab15429a530a594929051ca30cc1963245c0b616a2d0568ac1562a8540a714c1f03c8780d01983285d0b816c2d0590b01582003d0780d4190310600b81001f03c0740d81a),(recBits% 11 0xd0ca1742682bc4786f0592323642b5169ad25a2ab155aaa55278cf09e032864cc9191320560ab9562a8534a614b294524a414728a330658c91902e05b8b515a2ac550a91502943e07a0f21e0340670cc1943205d0b816c2d0580ae1542003f07c0f41e0350680c81883005e0840f81e03a0700d819),(recBits% 11 0x68750da1542684507786f05913205a6b4968aab554aa5541e43c2780ca193322560ab9552a8534a594a292520a28ca1923205c0b51682b8560ab1542a4538a614a1f03d0790ce1983285e0ba1702c8580ae1582003f07c0f01b0350680cc190310600b8168220420800f81d03806c0d019),(recBits% 11 0x68750da1542683505784f05e0324646c8990b205a8b4d692ac554aa5541e33c4784f0193324640ab9562aa534a594a29051ca3145198324640b816e2d8570ad1582ac550a915029c5307a0f01a03385e0ba1702d0590b015c2a84007c0f41b0340660c81882f05a0881001f03a0700d81a)]
theorem table37_0 : correct roots z37.1 d37_0 k37_0 = true := by decide +kernel
theorem single37_0 : fast roots z37.1 z37.2 d37_0 k37_0 1 = true := by decide +kernel
def q37_0 := quick z37.1 z37.2 d37_0 k37_0 2
theorem step37_0_0 : (pairRows.take 40).all q37_0 = true := by decide +kernel
theorem step37_0_1 : ((pairRows.drop 40).take 40).all q37_0 = true := by decide +kernel
theorem step37_0_2 : (((pairRows.drop 40).drop 40).take 40).all q37_0 = true := by decide +kernel
theorem step37_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q37_0 = true := by decide +kernel
theorem double37_0 : fast roots z37.1 z37.2 d37_0 k37_0 2 = true := by
  change pairRows.all q37_0 = true
  apply joinRows 40 step37_0_0
  apply joinRows 40 step37_0_1
  apply joinRows 40 step37_0_2
  exact step37_0_3
theorem checked37_0 : check roots z37.1 z37.2 d37_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table37_0 single37_0 double37_0
theorem pass37 : certify roots z37.1 z37.2 d37_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked37_0,Bool.and_self]
  · decide +kernel
theorem ready37 : ready (base roots) (OddTwo.Small.colour z37.1) z37.2 := word lab tri pass37
def z38 : ℕ × Shade := ((recBits% 11 0xe11c2148a90d2081502203282502a0121240444885061822864488810920c41450093112220428620a41442804a092114220310560981201a), 4)
def d38_0 : Data := ⟨![[(8, 2), (3, 0), (2, 6), (6, 1), (5, 5)], [(8, 6), (4, 2), (0, 7), (7, 8), (2, 1)], [(0, 8), (8, 1), (3, 3), (1, 7), (5, 6)], [(7, 2), (6, 3), (1, 0), (4, 1), (8, 8)]], ![[[12], [40], [68]], [[20], [20, 136]], [[10], [34], [40]], [[66], [80], [192]]]⟩
def k38_0 : Cache := ![(recBits% 11 0xd0da1942e84d08a0f419e23c2780c8d91321640b4d692d15a0ab155aa83c4784f0194324644c81552a8538a614b292518a28ca1902dc5a8b415a2b0558aa15029c5307c0f61e83c0680ce1943205e0ba16c2d0590b015c2b0550800fc1b0350680c81802f05a0881081f03c0740e019),(recBits% 11 0x1a1d4368650ba13422833c4784f05e0324642c816a2d25a0ab1552a93c878cf11e13c0650c91902ae558aa95429c534a614a292520a30cb194324640b616a2d0570ad1582ac550a91502943e07b0f41e0338640bc1742e0590b01541f83e0780d81a0330640c41802e05a0841001f03c0700d019),(recBits% 11 0x343a8650aa1342283bc4786f09e0bc0644c85902d45a6b4968ad0556aa5541e33c4784f0194326648c89582ae558aa95429c530a594a29051ca30cb1902dc5b0b51562a8540a714c1f03d8790f01a0330650c81702d85a0b21602b04007e0f41e0360660c41802e0440800f81e03a0700d81a),(recBits% 11 0xd0da1742a84507a0d415e23c3648c8d913215a8b4968aac556aa9549e43c6788f0192320560ab9562a8538a694929051ca28cc194324640b716c2d45a0ae15a2a8548a814e2983e07a0f21e0340660ca1902f05b0b41642b8550800fc1f03d06a0cc190310600bc1702d0440840f81e03a0700d019)]
theorem table38_0 : correct roots z38.1 d38_0 k38_0 = true := by decide +kernel
theorem single38_0 : fast roots z38.1 z38.2 d38_0 k38_0 1 = true := by decide +kernel
def q38_0 := quick z38.1 z38.2 d38_0 k38_0 2
theorem step38_0_0 : (pairRows.take 40).all q38_0 = true := by decide +kernel
theorem step38_0_1 : ((pairRows.drop 40).take 40).all q38_0 = true := by decide +kernel
theorem step38_0_2 : (((pairRows.drop 40).drop 40).take 40).all q38_0 = true := by decide +kernel
theorem step38_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q38_0 = true := by decide +kernel
theorem double38_0 : fast roots z38.1 z38.2 d38_0 k38_0 2 = true := by
  change pairRows.all q38_0 = true
  apply joinRows 40 step38_0_0
  apply joinRows 40 step38_0_1
  apply joinRows 40 step38_0_2
  exact step38_0_3
theorem checked38_0 : check roots z38.1 z38.2 d38_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table38_0 single38_0 double38_0
theorem pass38 : certify roots z38.1 z38.2 d38_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked38_0,Bool.and_self]
  · decide +kernel
theorem ready38 : ready (base roots) (OddTwo.Small.colour z38.1) z38.2 := word lab tri pass38
def batch : Palette := [z36, z37, z38]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact ready36
  · exact ready37
  · exact ready38
end EFL13M33Three.QuadNine.OddFour.Cells.Y6.B36
