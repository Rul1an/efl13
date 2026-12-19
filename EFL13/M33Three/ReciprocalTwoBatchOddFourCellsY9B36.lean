module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B36
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [224, 292, 328, 400]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z36 : ℕ × Shade := ((recBits% 11 0x390a90c9192102a04c08704e05112204168150214228044888910212420838a3114220420620c21802984808a0c01301902c0500700d), 0)
def d36_0 : Data := ⟨![[(2, 6), (8, 5), (5, 4), (4, 3), (7, 2)], [(5, 7), (2, 4), (6, 1), (3, 3), (8, 6)], [(8, 8), (0, 7), (6, 4), (7, 1), (4, 6)], [(5, 2), (7, 7), (3, 6), (8, 1), (1, 4)]], ![[], [[12], [68], [12, 258]], [[65], [18, 65]], [[258], [40, 258]]]⟩
def k36_0 : Cache := ![(recBits% 11 0x1a1d4368650aa1342283d05556aa95429752ca5546a8c516a2943a8650a650c91902b055cab15529c530a594a292520a394628a3d0788f019832c648c815c2b4550a91502985287c0f41e43c0680cc1942f05c0b61682b8560aa1001f83e07a0d81a8340660c81883005c0b41082003e0740e01b02604808810),(recBits% 11 0x1a1b43285d08a0f41a82aac554aa55429852ea594a28e51aa3145a8a512a1d4328532864cc89902b055ca714b294524a414628a3d0798f21e2330650c915c2b4560ab1522a05307c0f41e4340670cc1902f05d0b61682c8580ae1582a8400780d81a0330640c41782d0440841001e03a0700d8190240440800f),(recBits% 11 0x1a1d43686509a1141d562aa552aa14c29652aa514728c516a2543a85326644c81582ae550a714d296528a49481e63c8788f019832c650c915c2b4560ab1542a4538a50f61e83c0670cc1942e05b0b41602b8550800f81e83c06c0d41a0330640c41802d0440841001f03c0740e01b0320480880f),(recBits% 11 0x68650aa1341e83505558aad5429852ea594a28d518a2944a8850ea14ca193324644c81582ae558aa14d29852ca514929051ca31451e83cc790f119832c648ad1582ac548a714c1f03d8780d019c330650c81702d85a0b21602b8560800f41e0350660c81802e05a0841001f03a0700d81a0320480800f)]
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
def z37 : ℕ × Shade := ((recBits% 11 0x69149292324205409808e09c0a2244084d042062825008810b20c4106008910e18c2884a090118228310600a81482804a0680680c), 1)
def d37_0 : Data := ⟨![[(7, 7), (3, 6), (5, 5), (8, 3), (6, 0)], [(6, 7), (2, 6), (7, 3), (1, 0), (8, 2)], [(0, 7), (5, 3), (6, 2), (8, 5), (4, 4)], [(8, 8), (4, 7), (5, 4), (7, 2), (2, 5)]], ![[[40], [136], [80, 136]], [[258], [80, 258]], [[65], [80]], [[20], [132], [20, 33]]]⟩
def k37_0 : Cache := ![(recBits% 11 0xd0ea1942a84d07a0d415562ab530a5d4b29551ca354628b512a2143a86324644c81572ac554aa14d29852ca514828c5147a0f31e23c0658c815c2b4558aa1522a0530a50f81ec3d0780d019c330650c81782e85b0b41642c0570aa1001f03c06c0d41a0310600bc168220420800f81e03806c0d0190260440800f),(recBits% 11 0xd0ca1542283d06a0aab155aa9550a614ba9451ca2d45289510a1942994326644ac1572ac538a614b292520a39461e83cc790f11e0330650c91902b0558aa1522a0538a614a1f03d87a0f21e0338660c81782e05b0b41642c0570aa1001f83c06c0d01983005e0b8168220400780e81b03204c0800f),(recBits% 11 0x1a1d43285d0aa1341e832ac554aa55429852ea594aa9451ca354628b514a2143a86326640ac1572aa550a714d296528a49461e63c8780cc196328640ae15a2a8548a814e1ec3d0790f019c328640b816c2d0580ae1582003f07c0f01b0350680cc1883005c0841001f03c0740e01b03404c09011),(recBits% 11 0xd0ea1b43285d09a1141e832aa552aa14b29551ca3145a8a512a1942994326648c81572ac554aa14e29a530a594828e518a28f41e63c0660cb192320570ab1542a4540a60f81ec3d0660c81742e05a0b21602b85507e0f81e83c06c0d41a0320620bc1702d04207c0f01c0360680c8130240440800f)]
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
def z38 : ℕ × Shade := ((recBits% 11 0x1c832464840a80d015c138170088910a124148210394322444084105208308608a210c210310600a0124240460660a8148280480680c80d), 4)
def d38_0 : Data := ⟨![[(8, 5), (5, 2), (6, 6), (4, 7), (7, 1)], [(7, 0), (3, 3), (8, 7), (5, 8), (2, 2)], [(8, 8), (5, 1), (0, 7), (6, 2), (4, 0)], [(8, 1), (2, 7), (1, 8), (7, 3), (3, 2)]], ![[[48], [48, 130]], [[12]], [[80], [9, 80], [33, 80]], [[10], [12]]]⟩
def k38_0 : Cache := ![(recBits% 11 0x343a86d0ca1742684506556aa55429752ca554a28d518a2d4428750ca14ca191320560ab95529a52ca5149290518a28f41e0330658ca1902b8568ac1542a4540a70f81e83c8660ca1902f05c0b61682c8570ac1542003f07c0f41e0360680cc1903005e0b81682204207c0f01d03806c0d0190260480880f),(recBits% 11 0xd0ea1b42e85509a1141a82aac556aa94ba9652aa3946a8c516a2543a86328648c89902ae558aa95429c534a614b294524a414728a3d0790f11e0330650c815c2b0558a914e2985287c0f61e83c0670cc1943205e0ba1702d0590b015c2b05507c0f01b0350640c41802f05a0841001f03c0700d81a0240440800f),(recBits% 11 0x68750da1942e84d08a0cab155aaa552aa14c29752ca554a28e51aa3145a8a512a2143192322560ab1552a8538a614a292518a28f31e43c0660cb194320568ac1542a4540a50f61e83c8780ce1983205d0b816c2d0580ac1542003f07c0f41b0350660c81883005a0881082003e0780e01a03204c0800f),(recBits% 11 0x1a1d43685d09a1141e832aa552aa14c296528a3945a8a512a1942994326644c81582ae558aa14e29a52ca494728c5147a0f31e43c4780cb194324640ae15a2ac550a915029c530a50f61e83c8780d019c3305e0b61682c8580ae1582a83f0780d41903005e0b81102103c0740e01b0320480800f)]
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
def z39 : ℕ × Shade := ((recBits% 11 0xe42c814869049081502604383424825032054085008911122042884906208288508a0114218428610a2140258460640c4150280480540680c), 0)
def d39_0 : Data := ⟨![[(6, 4), (5, 5), (8, 2), (0, 8), (7, 1)], [(3, 4), (6, 2), (4, 6), (8, 8), (2, 5)], [(4, 7), (7, 6), (5, 3), (8, 4), (2, 8)], [(3, 8), (1, 1), (7, 3), (8, 6), (5, 2)]], ![[[65], [65, 130]], [[12], [24]], [[20], [132], [40, 132]], [[130], [12, 130]]]⟩
def k39_0 : Cache := ![(recBits% 11 0x343a86d0ba1542683505556aa954aa852ea594aa8d516a2943a8650a64cc91912b055cab15529c534a614b29251c7a0f31e43c0660cb194320570ad1582a4538a50f81ec3c8780d019c330650c81782e05b0b41642b8560800fc1f03d0780d81a8340640bc1702d0440841001f03c0740d0190260440800f),(recBits% 11 0x1a1d43285d0aa1341e83505558aad552a952ea594aa8e51aa3145289510a1d4328532864cc81572ac550a714d294520a39451e83cc788f019832c650c915c2b4560ab1522a0530a50f81ec338650c81782d85a0b21602b03f07a0d41a0330620c01782e0420800f81e03806c0c8130240440800f),(recBits% 11 0xd0ea1942e84d07a0d415562ab554aa14b29451ca354628a512a2143994326648c89572ac554a714d298528a494828e518a28f41e63c4660cb1922b8558aa1522a05287c0f61e83c8670ca1742e05b0b215c2b03f07c0f01b0350680cc190310600bc1702d0420800f81e03806c0d0190260480800f),(recBits% 11 0xd0ea1942a84d07a0d415562ab552a614ba95528a3545289510a1942994326648c81582ae558aa95429c530a514929051ca31451e63c8788f0196328648ad1582a8538a614a1ec3d0790d019c328640bc1742e0590b015c2b0550800f81e83606a0d01883005e0881082003c0700d81a03204c0900f)]
theorem table39_0 : correct roots z39.1 d39_0 k39_0 = true := by decide +kernel
theorem single39_0 : fast roots z39.1 z39.2 d39_0 k39_0 1 = true := by decide +kernel
def q39_0 := quick z39.1 z39.2 d39_0 k39_0 2
theorem step39_0_0 : (pairRows.take 40).all q39_0 = true := by decide +kernel
theorem step39_0_1 : ((pairRows.drop 40).take 40).all q39_0 = true := by decide +kernel
theorem step39_0_2 : (((pairRows.drop 40).drop 40).take 40).all q39_0 = true := by decide +kernel
theorem step39_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q39_0 = true := by decide +kernel
theorem double39_0 : fast roots z39.1 z39.2 d39_0 k39_0 2 = true := by
  change pairRows.all q39_0 = true
  apply joinRows 40 step39_0_0
  apply joinRows 40 step39_0_1
  apply joinRows 40 step39_0_2
  exact step39_0_3
theorem checked39_0 : check roots z39.1 z39.2 d39_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table39_0 single39_0 double39_0
theorem pass39 : certify roots z39.1 z39.2 d39_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked39_0,Bool.and_self]
  · decide +kernel
theorem ready39 : ready (base roots) (OddTwo.Small.colour z39.1) z39.2 := word lab tri pass39
def batch : Palette := [z36, z37, z38, z39]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready36
  · exact ready37
  · exact ready38
  · exact ready39
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B36
