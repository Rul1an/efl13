module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B32
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z32 : ℕ × Shade := ((recBits% 11 0x721641b0108a1041181302203405808c051522945084d02a042844c49810b18a28c49090114140250480480580700d), 1)
def d32 : Data := ⟨![[(2, 7), (4, 8), (5, 6), (6, 5), (8, 4)], [(2, 6), (4, 7), (5, 3), (7, 4), (8, 0)], [(0, 5), (1, 2), (3, 6), (4, 3), (6, 7)], [(3, 4), (5, 7), (6, 6), (7, 5), (8, 8)]], ![[[36], [80], [36, 80]], [[160]], [[3], [18], [3, 80]], [[40], [264], [40, 192]]]⟩
def k32 : Cache := ![(recBits% 11 0x1a554a694517a2d45686d0ca1742a84507a0cf11e13c1780c9191b21640a614ba96512a2143a8650a648c814e298528a494728c514660cb1902e05a8ad1562a83e07b0f41e0340670cc1782e05a0620c01782e05a0881082003e0700d81a0260480800f),(recBits% 11 0x1a574aa94d28a2f45a8ad0da1742a84507a0af11e13c1780c859029852ca5544a8650a650c919029c534a614b294520a394628a330658c91902e05b8b515c2ac5507b0f41e0340670cc1782e85c0b40c41802f05c0b41082003e0740d81a02604808810),(recBits% 11 0x1a594ae94d18a2f45a8a50ea1942a84507a0cf0de13c0648c8d91321640a614ba9652aa5144a8750c648c899029a530a514828e518660cb1923205c0b716c2d4570ad1582a83e0790f01a0330650c81782e0310600b8110210400780e81c03606809812),(recBits% 11 0x695529a2f45a8ad14a1b43285d0aa1141e82bc4782f0192322640a594aa94512a1d4328532864cc894d296528a494828c514658ca1702d85a0ae15a2b03e07b0f41e4340670cc1943205e0b816c2d0310600bc170220420800f81e03a0700d81a0260480800f)]
theorem table32 : correct roots z32.1 d32 k32 = true := by decide +kernel
theorem single32 : fast roots z32.1 z32.2 d32 k32 1 = true := by decide +kernel
def q32 := quick z32.1 z32.2 d32 k32 2
theorem step32_0 : (pairRows.take 40).all q32 = true := by decide +kernel
theorem step32_1 : ((pairRows.drop 40).take 40).all q32 = true := by decide +kernel
theorem step32_2 : ((pairRows.drop 40).drop 40).all q32 = true := by decide +kernel
theorem double32 : fast roots z32.1 z32.2 d32 k32 2 = true := by
  change pairRows.all q32 = true
  apply joinRows 40 step32_0
  apply joinRows 40 step32_1
  exact step32_2

theorem tray32 : OddFour.Cells.check roots z32.1 z32.2 d32 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table32 single32 double32
theorem pass32 : certifyFull roots z32.1 z32.2 d32 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray32,by decide +kernel⟩
theorem ready32 : readyFull (base roots) (OddTwo.Small.colour z32.1) z32.2 := wordFull lab tri pass32
def z33 : ℕ × Shade := ((recBits% 11 0x390b2058384304205405808a011522942681902a042844c89893021242083105144244450880c01442804904e0580a00c), 5)
def d33 : Data := ⟨![[(1, 8), (3, 3), (4, 6), (5, 7), (6, 2)], [(0, 2), (2, 4), (3, 0), (4, 7), (8, 6)], [(1, 7), (4, 8), (5, 6), (7, 2), (8, 0)], [(2, 6), (5, 3), (6, 1), (7, 4), (8, 7)]], ![[[18], [66], [18, 40]], [[264], [20, 264], [80, 264]], [[18]], [[160], [260], [40, 260]]]⟩
def k33 : Cache := ![(recBits% 11 0xd2ba554a28c517a2d4568a50ea1b43285d09a1141e82bc3784f05e0324644c859029852ea594aa8950ea1942993322640a694c290518a28cc1943205b0b51682b8560ab0f81ec3c0680ce1902e85b0620c0178220420800f81d03806c0d01902604808810),(recBits% 11 0x34ae94d17a2d45286d0ca1542283d06788f0de0bc0648c8d91321640a614ba96528a2543a86328648c814e29a530a594a29051ca30cc1963205c0b716c2b8568ac1562a83e0790f01a0330640bc1702d8310600b81102103c0740e01b02604808810),(recBits% 11 0x695529a5145e8b515a294368650ba1141e83505784f05e0324642c814c296528a2543a8632864cc919029c534a614b292520a314519832c648c81702d45a0ae15a2ac3e07b0f41e0340670cc1902f05c0620c01782d0420800f81d03806c0d01902604808810),(recBits% 11 0x34ae95529a5145e8ad0ca1742a84507a0af11e0bc0648c814c29652aa1d43285328644c814e29a528a494828c330650c81702dc5b0ae15a2b05507c0f61e43c0680ce1982f05d0b816c2d0310600bc1702d0440841001f03a0700d81a0260480800f)]
theorem table33 : correct roots z33.1 d33 k33 = true := by decide +kernel
theorem single33 : fast roots z33.1 z33.2 d33 k33 1 = true := by decide +kernel
def q33 := quick z33.1 z33.2 d33 k33 2
theorem step33_0 : (pairRows.take 40).all q33 = true := by decide +kernel
theorem step33_1 : ((pairRows.drop 40).take 40).all q33 = true := by decide +kernel
theorem step33_2 : ((pairRows.drop 40).drop 40).all q33 = true := by decide +kernel
theorem double33 : fast roots z33.1 z33.2 d33 k33 2 = true := by
  change pairRows.all q33 = true
  apply joinRows 40 step33_0
  apply joinRows 40 step33_1
  exact step33_2

theorem tray33 : OddFour.Cells.check roots z33.1 z33.2 d33 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table33 single33 double33
theorem pass33 : certifyFull roots z33.1 z33.2 d33 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray33,by decide +kernel⟩
theorem ready33 : readyFull (base roots) (OddTwo.Small.colour z33.1) z33.2 := wordFull lab tri pass33
def z34 : ℕ × Shade := ((recBits% 11 0x721d81b0108a10c12821019812825008a108a1040a508a0931214424840c618a3105108a11218430050094120130240340580a80f), 4)
def d34 : Data := ⟨![[(0, 1), (1, 2), (3, 7), (4, 0), (5, 8)], [(0, 3), (5, 1), (6, 8), (7, 0), (8, 2)], [(2, 7), (3, 0), (5, 2), (6, 5), (8, 1)], [(1, 3), (3, 8), (4, 2), (6, 1), (7, 7)]], ![[[3], [3, 24]], [[65], [129]], [[36], [260]], [[24], [66], [24, 66]]]⟩
def k34 : Cache := ![(recBits% 11 0x69652ba534a28c517a2d4568a50ea1942a84d08a0f419e23c3784f05e0323644c859029852ea594aa94512a2143994324644c814e29a528a494728c32c648c816c2d45a0ad1582a83e0790f01a0330650bc1702d0310600b8110210400780e81c03606809011),(recBits% 11 0x34ae95529a5145e8b515a2943285d0aa1141e833c4782f0192322640a614b29550ea18ca193322640a714d296528a494619832c650c81702d85a0ae15a2b05507c0f61e83c8680ce1983205e0ba1702d85a0620c01782e0440841001f03c0740e01b03404c09010),(recBits% 11 0xd2ba554a28b515a1b43285508a0f41a82bc4784f05e0324642c814c29752ca5544a8850ca14ca192322640a714c296524a394519832c640b816e2b8568ab1541f03d87a0f019c330650bc1702d85a0620bc168220420800f81d03806c0d0130240440800f),(recBits% 11 0xd2ca574aa94518a2f45a8ad14a1d4368650ba1342283d06a0af09e0bc0646c8990b2052ea594aa8850ca14ca191320530a594928e518a28cc196328640b816e2d85a8b415c2b4560ab0f81ec340650c81782e85b0620c01782d0440841001f03a0700d81a03204c09011)]
theorem table34 : correct roots z34.1 d34 k34 = true := by decide +kernel
theorem single34 : fast roots z34.1 z34.2 d34 k34 1 = true := by decide +kernel
def q34 := quick z34.1 z34.2 d34 k34 2
theorem step34_0 : (pairRows.take 40).all q34 = true := by decide +kernel
theorem step34_1 : ((pairRows.drop 40).take 40).all q34 = true := by decide +kernel
theorem step34_2 : ((pairRows.drop 40).drop 40).all q34 = true := by decide +kernel
theorem double34 : fast roots z34.1 z34.2 d34 k34 2 = true := by
  change pairRows.all q34 = true
  apply joinRows 40 step34_0
  apply joinRows 40 step34_1
  exact step34_2

theorem tray34 : OddFour.Cells.check roots z34.1 z34.2 d34 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table34 single34 double34
theorem pass34 : certifyFull roots z34.1 z34.2 d34 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray34,by decide +kernel⟩
theorem ready34 : readyFull (base roots) (OddTwo.Small.colour z34.1) z34.2 := wordFull lab tri pass34
def z35 : ℕ × Shade := ((recBits% 11 0x1c8760ac0d808410460840a81101a02b02504a0114a12422840a0932262418820c6120224440620c01282482504806c0a80c), 4)
def d35 : Data := ⟨![[(4, 7), (5, 6), (6, 8), (7, 1), (8, 2)], [(1, 7), (3, 8), (4, 3), (6, 1), (7, 6)], [(0, 7), (2, 5), (5, 8), (6, 3), (8, 0)], [(0, 8), (3, 7), (4, 1), (5, 2), (7, 3)]], ![[[80], [36, 80], [80, 160]], [[18], [18, 264]], [[65], [260], [40, 65]], [[9], [9, 36], [9, 80]]]⟩
def k35 : Cache := ![(recBits% 11 0x1a554a694517a2d4568a50da1942e85508a0f415e23c1780c9191320530a594aa8950ea1942993322538a694b294524a414628a330658ca1902e05b0b415c2b4560aa0f81ec3d0790d019c330650bc1742e0310600bc1702d0440840f81e03806c0d0190260440800f),(recBits% 11 0xd2ca554a28c517a2b4528750da1942e84507a0d415e13c1780c8d91321640a5d4b295510a1d43285328644c814e29852ca494728c514660cb1943205c0b616a2d0570ad1561f03d8780d019c328640ba16c1883005a0881082003a0700d81a03204c08810),(recBits% 11 0x1a574aa94d28a2d45286d0ca1542283d06788f09e0bc0648c8d9029852ea594428750c650c9191320530a594a29251c658c91902e05b8b415c2ac5507c0f61e83c0670cc1902f05d0b816c2d03105e0b81102103c0740e01b02604808810),(recBits% 11 0xd2ca574a28bd16a2b4528750da1942e85509a1141e833c3784f05e0322642c814ba96528a2143a86328644c814e29a530a594a292520a3946198328640b816a2d0560ab1541f03d8780d019c328640bc1742d85a0600bc1102104007c0e81b03404c09010)]
theorem table35 : correct roots z35.1 d35 k35 = true := by decide +kernel
theorem single35 : fast roots z35.1 z35.2 d35 k35 1 = true := by decide +kernel
def q35 := quick z35.1 z35.2 d35 k35 2
theorem step35_0 : (pairRows.take 40).all q35 = true := by decide +kernel
theorem step35_1 : ((pairRows.drop 40).take 40).all q35 = true := by decide +kernel
theorem step35_2 : ((pairRows.drop 40).drop 40).all q35 = true := by decide +kernel
theorem double35 : fast roots z35.1 z35.2 d35 k35 2 = true := by
  change pairRows.all q35 = true
  apply joinRows 40 step35_0
  apply joinRows 40 step35_1
  exact step35_2

theorem tray35 : OddFour.Cells.check roots z35.1 z35.2 d35 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table35 single35 double35
theorem pass35 : certifyFull roots z35.1 z35.2 d35 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray35,by decide +kernel⟩
theorem ready35 : readyFull (base roots) (OddTwo.Small.colour z35.1) z35.2 := wordFull lab tri pass35
def batch : Palette := [z32, z33, z34, z35]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready32
  · exact ready33
  · exact ready34
  · exact ready35
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B32


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B36
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z36 : ℕ × Shade := ((recBits% 11 0x360ac042282702a04c0880ac09412814528a1092104085049810a21241c630c5188284490620c01442804b04c0940c80e), 2)
def d36 : Data := ⟨![[(1, 1), (3, 0), (5, 3), (7, 8), (8, 6)], [(0, 3), (2, 6), (3, 7), (5, 1), (6, 0)], [(1, 5), (2, 7), (3, 8), (4, 1), (6, 3)], [(0, 5), (4, 6), (5, 8), (7, 7), (8, 3)]], ![[[34], [160], [34, 260]], [[5], [9], [9, 34]], [[18], [20], [24]], [[160]]]⟩
def k36 : Cache := ![(recBits% 11 0xd2ba554a28b515a294368650ba1141e83505788f09e0bc0642c814c29652aa5144a8750c650c9992322640a694c296524a394628a330658c81702dc5a8b415c2b43e07b0f41e0340670ca1902f05c0b60c01782d0440841001f03a0700d81902604808810),(recBits% 11 0xd2ca574a694518a2f45a8a50ea1b42e85509a1141e833c3784f05e0324644c814c29752ca5144a8750c64cc9191320534a614a29051ca30cc1923205c0b61682b0558aa0f81ec3c8780d019c3305e0ba1702d85a0620c0110210400780e01b02604808810),(recBits% 11 0xd2ca574a694518a2f4528750da1942684507a0d415e1bc2782f0192323644c859029852ea5944a8750ca14c9191320534a614b290518a28cc196324640b816e2d85a0ae15a2b05587c0f21983205e0b60c41802e05a0881082003a0700d81902604808810),(recBits% 11 0xd2ba554a694517a2b4528650ba1542283d06788f09e0bc0648c814c29652aa2543a8632864cc919029c534a614a292520a30cc196324640b816e2d45a0ae15a2ac5507c0f61e8338660c81782e85a0620c0178220420800f81e03a0700d81a02604808810)]
theorem table36 : correct roots z36.1 d36 k36 = true := by decide +kernel
theorem single36 : fast roots z36.1 z36.2 d36 k36 1 = true := by decide +kernel
def q36 := quick z36.1 z36.2 d36 k36 2
theorem step36_0 : (pairRows.take 40).all q36 = true := by decide +kernel
theorem step36_1 : ((pairRows.drop 40).take 40).all q36 = true := by decide +kernel
theorem step36_2 : ((pairRows.drop 40).drop 40).all q36 = true := by decide +kernel
theorem double36 : fast roots z36.1 z36.2 d36 k36 2 = true := by
  change pairRows.all q36 = true
  apply joinRows 40 step36_0
  apply joinRows 40 step36_1
  exact step36_2

theorem tray36 : OddFour.Cells.check roots z36.1 z36.2 d36 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table36 single36 double36
theorem pass36 : certifyFull roots z36.1 z36.2 d36 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray36,by decide +kernel⟩
theorem ready36 : readyFull (base roots) (OddTwo.Small.colour z36.1) z36.2 := wordFull lab tri pass36
def z37 : ℕ × Shade := ((recBits% 11 0x1c8360e1141282304204c0880d015813015008a91421240a810a11412804c08310418c288508a0124240448510a0128248270360380680c), 8)
def d37 : Data := ⟨![[(1, 1), (2, 6), (3, 2), (6, 3), (7, 0)], [(0, 2), (3, 3), (4, 1), (5, 0), (8, 5)], [(1, 4), (4, 5), (6, 2), (7, 7), (8, 1)], [(0, 1), (2, 2), (3, 6), (5, 3), (6, 4)]], ![[[66], [192], [34, 192]], [[24], [24, 65], [24, 257]], [[80], [80, 258], [80, 264]], []]⟩
def k37 : Cache := ![(recBits% 11 0x69652ba534a28c517a2d4528750ca1742684507a0af09e0323644c854ba96528a1d43285328648c899029852ca494728c514660cb1923205c0b716c2d0570ad1561ec3c8780d01983205e0ba1701883005c0b4110210400700d81902604808810),(recBits% 11 0xd2ba554a28bd16a2b45286d0ca1542283d06788f0de13c1780c9190b20530a5d4b295528a254428732864cc899029c530a594a29051ca30cc1943205b0b51682b8560ab0f81e0340670c81782e85b0b40c41802f0440841001f03c0740d81a02604808810),(recBits% 11 0xd2ba554a68b515a294368650ba1141e83505788f05e0322642c814c29652aa2543a8650a650c814e29a52ca494828a330650c91902e05b8b61682b8568ab0f81ec3d0780d019c330640bc1742e0310600bc1702d0440841001f03a0700d81a03204c08810),(recBits% 11 0x34ae94d28a3145e8b514a1d43285d0aa13422833c3782f0192322642a5d4b294512a1d43193324644c814d29852ca514828e518660c91902e05b0b415c2b05507c0f61e43c0680cc1902f05d0b61681883005c0881082003c0740e01b02604808810)]
theorem table37 : correct roots z37.1 d37 k37 = true := by decide +kernel
theorem single37 : fast roots z37.1 z37.2 d37 k37 1 = true := by decide +kernel
def q37 := quick z37.1 z37.2 d37 k37 2
theorem step37_0 : (pairRows.take 40).all q37 = true := by decide +kernel
theorem step37_1 : ((pairRows.drop 40).take 40).all q37 = true := by decide +kernel
theorem step37_2 : ((pairRows.drop 40).drop 40).all q37 = true := by decide +kernel
theorem double37 : fast roots z37.1 z37.2 d37 k37 2 = true := by
  change pairRows.all q37 = true
  apply joinRows 40 step37_0
  apply joinRows 40 step37_1
  exact step37_2

theorem tray37 : OddFour.Cells.check roots z37.1 z37.2 d37 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table37 single37 double37
theorem pass37 : certifyFull roots z37.1 z37.2 d37 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray37,by decide +kernel⟩
theorem ready37 : readyFull (base roots) (OddTwo.Small.colour z37.1) z37.2 := wordFull lab tri pass37
def z38 : ℕ × Shade := ((recBits% 11 0xe42c81606c0420827026034055028a90820640a810a0932262428841071882885008a112220310610c0148258250480640c015), 1)
def d38 : Data := ⟨![[(0, 4), (2, 5), (3, 0), (4, 3), (7, 6)], [(0, 5), (4, 0), (5, 8), (6, 4), (8, 7)], [(1, 6), (3, 2), (5, 4), (6, 7), (7, 8)], [(2, 7), (3, 8), (5, 6), (7, 3), (8, 4)]], ![[[9], [20], [20, 192]], [[65], [24, 65]], [[34], [160], [66, 160]], [[260], [160, 260]]]⟩
def k38 : Cache := ![(recBits% 11 0x1a594ae94d28a3145e8b514a1d4368650ba1542283d06786f05e0323644c859029752ca514428750c650c9191320538a694c294524a414728c330658c81702dc5a0ae15a2b0558aa0f81e43c0680cc1782e05b0b40c4170220400780e81c03604c09010),(recBits% 11 0x34ae95529a5145e8ad14a1b43285d0aa1141e833c4784f0192323642c814c29752ca554a28850ea18ca192320538a614b292518660cb1922e05b8b415a2ac5507b0f41e0340660c81782e85a0620c01782e0440841001f03c0740e01b03404c09011),(recBits% 11 0x34b295d2aa5145e8b515a2943a86d0ca1342283d06784f05e0323640a5d4b295528a1d43285328648c814e29852ca394628a330658c81702dc5a8b415c2ac3e07a0f01a0338650c81742e05b0620c01782d0440841001f03a0700d81902604808810),(recBits% 11 0xd2ba554a28bd16a1b43285d0aa1141a82bc4784f05e0324642c814c29652aa2543a8632864cc9191320538a694c296528a494828e514660cb1902e05b8b515c2b45587c0f61e8338660ca1782e85c0b40c41782d0440800f81d03806c0d0130240440800f)]
theorem table38 : correct roots z38.1 d38 k38 = true := by decide +kernel
theorem single38 : fast roots z38.1 z38.2 d38 k38 1 = true := by decide +kernel
def q38 := quick z38.1 z38.2 d38 k38 2
theorem step38_0 : (pairRows.take 40).all q38 = true := by decide +kernel
theorem step38_1 : ((pairRows.drop 40).take 40).all q38 = true := by decide +kernel
theorem step38_2 : ((pairRows.drop 40).drop 40).all q38 = true := by decide +kernel
theorem double38 : fast roots z38.1 z38.2 d38 k38 2 = true := by
  change pairRows.all q38 = true
  apply joinRows 40 step38_0
  apply joinRows 40 step38_1
  exact step38_2

theorem tray38 : OddFour.Cells.check roots z38.1 z38.2 d38 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table38 single38 double38
theorem pass38 : certifyFull roots z38.1 z38.2 d38 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray38,by decide +kernel⟩
theorem ready38 : readyFull (base roots) (OddTwo.Small.colour z38.1) z38.2 := wordFull lab tri pass38
def z39 : ℕ × Shade := ((recBits% 11 0x390b2042184104a08c0980d016023035028a914a1242284102a0428250099130214418828c7140248448880a01282484804c06c0a80c), 6)
def d39 : Data := ⟨![[(2, 3), (3, 7), (5, 5), (6, 2), (8, 8)], [(0, 0), (1, 5), (4, 2), (7, 1), (8, 4)], [(3, 2), (4, 4), (6, 7), (7, 0), (8, 1)], [(0, 5), (1, 0), (3, 8), (5, 7), (6, 1)]], ![[[264], [160, 264]], [[3], [258], [129, 258]], [[24], [24, 257]], [[3], [40]]]⟩
def k39 : Cache := ![(recBits% 11 0x34ae95517a2d4568650ba1542283d05784f05e0324642c814c29752ca254428750c650c919129c530a594a29251ca314519832c640b816e2d4570ad1561f03d87a0f01a0338660ca1782e85c0b40c41802f05a0841001f03a06c0d0130240440800f),(recBits% 11 0x34ae95529a5145e8b515a2943685508a0f419e23c2782f0192321640a614b295528a2543a8632864cc899029a530a514929051ca30cc194324640b716c2d45a0ae15a2b05507c0f61e4340650c81782e85a0600bc170220420800f01d03806809811),(recBits% 11 0x1a574aa94d17a2d4568a50da1942e84506a0af11e0bc0648c8990a9852aa5144a8750ca14ca193320538a694a292520a3145196328648b816e2d85a0ae15a2b0558aa0f81e8338660c81782e85a0620c0178220420800f81e03a0700d81a0240440800f),(recBits% 11 0x1a594ae94d28a3145e8b515a2943a86d0ca1542683d06786f05e0324644c859029852ca554a289510a1d43193324644c814d298528a414728c324640b816c2d45a0ae1582a83e07b0f019c330650c81782e05a0620c0170220420780e81c03606809011)]
theorem table39 : correct roots z39.1 d39 k39 = true := by decide +kernel
theorem single39 : fast roots z39.1 z39.2 d39 k39 1 = true := by decide +kernel
def q39 := quick z39.1 z39.2 d39 k39 2
theorem step39_0 : (pairRows.take 40).all q39 = true := by decide +kernel
theorem step39_1 : ((pairRows.drop 40).take 40).all q39 = true := by decide +kernel
theorem step39_2 : ((pairRows.drop 40).drop 40).all q39 = true := by decide +kernel
theorem double39 : fast roots z39.1 z39.2 d39 k39 2 = true := by
  change pairRows.all q39 = true
  apply joinRows 40 step39_0
  apply joinRows 40 step39_1
  exact step39_2

theorem tray39 : OddFour.Cells.check roots z39.1 z39.2 d39 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table39 single39 double39
theorem pass39 : certifyFull roots z39.1 z39.2 d39 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray39,by decide +kernel⟩
theorem ready39 : readyFull (base roots) (OddTwo.Small.colour z39.1) z39.2 := wordFull lab tri pass39
def batch : Palette := [z36, z37, z38, z39]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready36
  · exact ready37
  · exact ready38
  · exact ready39
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B36


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B40
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z40 : ℕ × Shade := ((recBits% 11 0x6c15808470460840a81302203301600a0d1421140c814a19322624188290418a288448880c418430052094124128240340600a00f), 7)
def d40 : Data := ⟨![[(1, 4), (4, 1), (5, 6), (7, 5), (8, 2)], [(0, 0), (1, 2), (3, 5), (4, 3), (6, 1)], [(0, 5), (2, 8), (3, 0), (6, 2), (7, 4)], [(3, 2), (4, 5), (5, 1), (6, 4), (8, 6)]], ![[[18], [18, 132]], [[9], [66], [9, 66]], [[132], [9, 132]], [[40], [18, 40]]]⟩
def k40 : Cache := ![(recBits% 11 0x34ae95529a5145e8b515a294368650ba1141e833c4784f05e0324642c814b295528a254328532864cc919029c534a614b292520a394628a330658c91702dc5a8b415c2b45587c0f61e83c0680ce1982f05d0620c01782e05a0881001f03a0700d81902604808810),(recBits% 11 0x1a594ae94d28a3145a8ad14a1d4368650aa1342283d06784f05e0324646c8990b20530a5d4b294512a2143a86324644c814d298520a394619832c648c81702dc5b0b515c2b05507c0f21e0340660ca1902f05c0b40c4170220420780e01b03404c09011),(recBits% 11 0x69652ba514628bd16a2943a86d0ca1742a84507a0cf09e0bc0646c8990296528a2143a86328648c814e296528a494728c32c648c81702dc5a0ae15a2b0558aa0f81ec3c8780ce1983205e0ba1702d85a0620c0170220420800e81c03604c09011),(recBits% 11 0xd2ba554a68bd16a2b45286d0ca1742a83d06a0af11e13c1780c9191b21640a614ba9652aa2143a8650a650c919029c530a594a29251ca31451983245c0b716a2d0570ad1562a83e07b0f41a0330640ba1702d0310600bc170220420800f01d0380680c8130240440800f)]
theorem table40 : correct roots z40.1 d40 k40 = true := by decide +kernel
theorem single40 : fast roots z40.1 z40.2 d40 k40 1 = true := by decide +kernel
def q40 := quick z40.1 z40.2 d40 k40 2
theorem step40_0 : (pairRows.take 40).all q40 = true := by decide +kernel
theorem step40_1 : ((pairRows.drop 40).take 40).all q40 = true := by decide +kernel
theorem step40_2 : ((pairRows.drop 40).drop 40).all q40 = true := by decide +kernel
theorem double40 : fast roots z40.1 z40.2 d40 k40 2 = true := by
  change pairRows.all q40 = true
  apply joinRows 40 step40_0
  apply joinRows 40 step40_1
  exact step40_2

theorem tray40 : OddFour.Cells.check roots z40.1 z40.2 d40 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table40 single40 double40
theorem pass40 : certifyFull roots z40.1 z40.2 d40 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray40,by decide +kernel⟩
theorem ready40 : readyFull (base roots) (OddTwo.Small.colour z40.1) z40.2 := wordFull lab tri pass40
def z41 : ℕ × Shade := ((recBits% 11 0xe41b05606c042284104e034055008a51421240e504a0132262420830c6188288458600a41442804a092098128240340600a00d), 6)
def d41 : Data := ⟨![[(1, 7), (4, 4), (5, 2), (7, 5), (8, 3)], [(3, 0), (4, 8), (6, 2), (7, 7), (8, 4)], [(0, 0), (3, 2), (5, 3), (6, 8), (8, 1)], [(0, 3), (2, 2), (3, 8), (4, 0), (6, 5)]], ![[], [[192], [192, 260]], [], [[80], [80, 260]]]⟩
def k41 : Cache := ![(recBits% 11 0x695529a5145e8b515a294368650ba1141e83505788f09e0bc0648c859029852ca5144a8750ca14c9992320538a694c296524a414728a330658c81702dc5a8b415c2b45587c0f61e83c0680ce1982f05d0b80c41802f05c0881001f03a0700d81a03204c09010),(recBits% 11 0xd2ba554a68bd16a294368650ba1141e83505788f0592322642c814b295528a2543a8532864cc814e29a52ca514828c514658ca1922e05b8b616a2b8568ac1541f03d87a0d01983205e0ba1702d03105e0b81102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x34ae95528a2d4568a50da1942e84507a0cf11e13c1646c859029852ea594aa94512a1d43194322640a614b294524a394619832c640b816e2d4570ab1541ec3d0780d019c330650c81782e85c0b61681883005e0881082003e0780e01b03404c09011),(recBits% 11 0x34ae94d28a3145e8a50ea1942e85509a1141e833c2782f0192323644c859029852ea594a289510a18c919129a530a594a29051ca30cc196324640b816c2d0570ad1562a83e0790f01a0330640bc1702d85a0620c0170210400780e81c03604c09011)]
theorem table41 : correct roots z41.1 d41 k41 = true := by decide +kernel
theorem single41 : fast roots z41.1 z41.2 d41 k41 1 = true := by decide +kernel
def q41 := quick z41.1 z41.2 d41 k41 2
theorem step41_0 : (pairRows.take 40).all q41 = true := by decide +kernel
theorem step41_1 : ((pairRows.drop 40).take 40).all q41 = true := by decide +kernel
theorem step41_2 : ((pairRows.drop 40).drop 40).all q41 = true := by decide +kernel
theorem double41 : fast roots z41.1 z41.2 d41 k41 2 = true := by
  change pairRows.all q41 = true
  apply joinRows 40 step41_0
  apply joinRows 40 step41_1
  exact step41_2

theorem tray41 : OddFour.Cells.check roots z41.1 z41.2 d41 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table41 single41 double41
theorem pass41 : certifyFull roots z41.1 z41.2 d41 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray41,by decide +kernel⟩
theorem ready41 : readyFull (base roots) (OddTwo.Small.colour z41.1) z41.2 := wordFull lab tri pass41
def z42 : ℕ × Shade := ((recBits% 11 0x720c228430460840b80cc09412814528a10320540850c9913126042884105208318620a3124220310500941242402403205c0700d), 0)
def d42 : Data := ⟨![[(0, 2), (1, 4), (3, 5), (5, 3), (7, 1)], [(2, 6), (4, 3), (5, 7), (6, 2), (8, 5)], [(3, 2), (4, 6), (6, 1), (7, 5), (8, 7)], [(2, 5), (5, 2), (6, 6), (7, 8), (8, 1)]], ![[[9], [34], [9, 36]], [[260]], [[264], [66, 264], [192, 264]], [[160], [20, 160], [160, 260]]]⟩
def k42 : Cache := ![(recBits% 11 0x69652ba534a28c516a2b4528750da1942a84d08a0ef0de13c0644c859029752ca554a28850ea18ca193324644c814e29a528a494728c330648c81702d85a0ac1541f03d8780ce198328640bc1742e05a0600b8110210400740e01b03404c09011),(recBits% 11 0x695d2aa5345e8b50da1942e85508a0f41a82bc4784f05e0324646c854c29752ca5544a8850ca14ca192320530a594a29251ca28cc196324640b816e2d4570ad1562a83e07b0f41e0340670cc1782e85a0620c01782e05a0881001f03a0700d81a02604808810),(recBits% 11 0x34ae95517a2d4568a50da1942e85508a0f41a82bc4782f0192322640a614b295528a1d4328532864cc814e296528a494828c514660cb1943245c0b716c2d45a0ae15a2ac5507c0f61e8340670c81742e05a0620c0170220420800f81d03806c0d0190260480880f),(recBits% 11 0x34ae94d28a2f45a8ad0ca1742a84507a0d415e23c1780c919029852ca5544a8750ca14ca191320538a694b292520a3145198328640b816e2d8568ac1541f03d87a0f21e0338660ca1782e85c0b61681802f05c0b4110210400740d81a0260480800f)]
theorem table42 : correct roots z42.1 d42 k42 = true := by decide +kernel
theorem single42 : fast roots z42.1 z42.2 d42 k42 1 = true := by decide +kernel
def q42 := quick z42.1 z42.2 d42 k42 2
theorem step42_0 : (pairRows.take 40).all q42 = true := by decide +kernel
theorem step42_1 : ((pairRows.drop 40).take 40).all q42 = true := by decide +kernel
theorem step42_2 : ((pairRows.drop 40).drop 40).all q42 = true := by decide +kernel
theorem double42 : fast roots z42.1 z42.2 d42 k42 2 = true := by
  change pairRows.all q42 = true
  apply joinRows 40 step42_0
  apply joinRows 40 step42_1
  exact step42_2

theorem tray42 : OddFour.Cells.check roots z42.1 z42.2 d42 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table42 single42 double42
theorem pass42 : certifyFull roots z42.1 z42.2 d42 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray42,by decide +kernel⟩
theorem ready42 : readyFull (base roots) (OddTwo.Small.colour z42.1) z42.2 := wordFull lab tri pass42
def z43 : ℕ × Shade := ((recBits% 11 0x1c8160ac0d8084304a0540980d011812814528a103941266414820a2142248480880c41442804a090098128240320580a80e), 0)
def d43 : Data := ⟨![[(0, 1), (4, 6), (5, 4), (7, 7), (8, 3)], [(0, 2), (3, 1), (4, 8), (6, 5), (7, 6)], [(1, 7), (3, 5), (5, 3), (6, 1), (8, 8)], [(1, 8), (2, 1), (4, 7), (6, 6), (7, 5)]], ![[], [[80], [129], [40, 80]], [[34], [34, 257], [34, 264]], [[18], [5, 18]]]⟩
def k43 : Cache := ![(recBits% 11 0x1a574aa94d28a2f4568a50da1942a84507a0cf11e0bc0648c859029852ca554a28950ea18ca193324640a714d29852ca514828e518660cb1902e05b8b51682b8568ab0f81ec3c0670cc1902f05d0b81681882f05c0881082003e0780e81c03604c09010),(recBits% 11 0x34b295d2aa3145e8b515a294368650ba1542683d06784f05e0323644c854ba9652aa5144286328644a714c296528a494728c32c650c81702d85a8b415c2b4560aa0f81ec3c0680ce1943205e0b61681883005e0881082003e0700d81a02604808810),(recBits% 11 0x34ae95528a2f45a8ad14a1b43285d08a0f415e23c2782f0192323642c814c29752ca554a28850ea1942994324644c814e29852ca494628a330658c81702dc5a0ae1561f03d87a0f01a0338650c81782e85c0620c0178220420800f81d03806c0d01902604808810),(recBits% 11 0x1a594ae95529a514628bd16a2943a8650ba1141e83505784f05e0323644c859029752ca514428750c650c899029c530a594928e518a28cc194324640b716c2d0570ad1581f03d8790f01a0338640ba16c1883005c0b4110210400740d81902604808810)]
theorem table43 : correct roots z43.1 d43 k43 = true := by decide +kernel
theorem single43 : fast roots z43.1 z43.2 d43 k43 1 = true := by decide +kernel
def q43 := quick z43.1 z43.2 d43 k43 2
theorem step43_0 : (pairRows.take 40).all q43 = true := by decide +kernel
theorem step43_1 : ((pairRows.drop 40).take 40).all q43 = true := by decide +kernel
theorem step43_2 : ((pairRows.drop 40).drop 40).all q43 = true := by decide +kernel
theorem double43 : fast roots z43.1 z43.2 d43 k43 2 = true := by
  change pairRows.all q43 = true
  apply joinRows 40 step43_0
  apply joinRows 40 step43_1
  exact step43_2

theorem tray43 : OddFour.Cells.check roots z43.1 z43.2 d43 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table43 single43 double43
theorem pass43 : certifyFull roots z43.1 z43.2 d43 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray43,by decide +kernel⟩
theorem ready43 : readyFull (base roots) (OddTwo.Small.colour z43.1) z43.2 := wordFull lab tri pass43
def batch : Palette := [z40, z41, z42, z43]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready40
  · exact ready41
  · exact ready42
  · exact ready43
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B40


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y5.B44
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [49, 76, 138, 352, 400]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z44 : ℕ × Shade := ((recBits% 11 0xe42c8360e0840a81302202c04604c058022a45084d021412804c88310418a288508a0122240450600a41442804b04e0640700d), 5)
def d44 : Data := ⟨![[(0, 7), (3, 3), (4, 4), (5, 6), (7, 2)], [(0, 4), (4, 0), (5, 1), (6, 6), (8, 2)], [(1, 3), (2, 6), (3, 2), (6, 1), (7, 4)], [(1, 1), (3, 6), (6, 2), (7, 3), (8, 4)]], ![[[40]], [], [[6], [6, 129], [6, 192]], []]⟩
def k44 : Cache := ![(recBits% 11 0xd2ca574aa94518a2f45a8ad14a1d4368650ba1342283bc3784f0591321640a5d4b295528a2143a8632864cc814e29a530a594a292520a39461983285c0b61682b8558aa0f81ec3c0680ce1942f05d0b61681883005e0841001f03c0740e01b03404c08810),(recBits% 11 0xd2ba554a28bd15a294368650ba1542283d06788f09e0bc0648c8d9029852ea594aa94512a2143194324640a714c294524a394619832c648c81702dc5a8b415c2b45587c0f61e0340670cc1902f05d0b81681883005e0b81082003e0780e81c03604c08810),(recBits% 11 0x1a594ae94d28a3145a8a50ea1b43285d09a1141e833c2782f0191b22642c814ba96528a1d43285328648c894e29852ca494728c514660cb1923205c0b716c2b4560ab0f81e43c0680ce1983205e0ba1702d8310600b8168220420740e01b03204c09011),(recBits% 11 0x695d2aa5145e8b515a1b43285d07a0d415e23c1780c9191321640a614b295528a2543a86328644c814e29a52ca494828c514660cb1943205c0b616a2d0568ac1561f03d87a0d019c330650c81782e85c0b60c41802f05a0881081f03a0700d81a03204c09011)]
theorem table44 : correct roots z44.1 d44 k44 = true := by decide +kernel
theorem single44 : fast roots z44.1 z44.2 d44 k44 1 = true := by decide +kernel
def q44 := quick z44.1 z44.2 d44 k44 2
theorem step44_0 : (pairRows.take 40).all q44 = true := by decide +kernel
theorem step44_1 : ((pairRows.drop 40).take 40).all q44 = true := by decide +kernel
theorem step44_2 : ((pairRows.drop 40).drop 40).all q44 = true := by decide +kernel
theorem double44 : fast roots z44.1 z44.2 d44 k44 2 = true := by
  change pairRows.all q44 = true
  apply joinRows 40 step44_0
  apply joinRows 40 step44_1
  exact step44_2

theorem tray44 : OddFour.Cells.check roots z44.1 z44.2 d44 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table44 single44 double44
theorem pass44 : certifyFull roots z44.1 z44.2 d44 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray44,by decide +kernel⟩
theorem ready44 : readyFull (base roots) (OddTwo.Small.colour z44.1) z44.2 := wordFull lab tri pass44
def z45 : ℕ × Shade := ((recBits% 11 0x360e1041282302603405808c0980b005008a908a1040a50899130214424628c414224848890114220318500941242402604a06c0b00c), 4)
def d45 : Data := ⟨![[(3, 3), (4, 6), (6, 1), (7, 8), (8, 5)], [(0, 8), (3, 7), (5, 0), (6, 3), (7, 5)], [(1, 0), (4, 5), (5, 6), (6, 2), (8, 3)], [(0, 5), (1, 3), (2, 0), (4, 2), (7, 6)]], ![[[24], [264]], [[65], [192]], [[34], [66], [258]], [[129], [132], [6, 129]]]⟩
def k45 : Cache := ![(recBits% 11 0x695d29a2f45a8a50da1942e85508a0f41a82bc4782f0192321640a614b295512a1d4328532864cc814e29a528a494828c514660cb1943245c0b716c2d45a0ad1582ac5507c0f41a0338640bc1742e05a0620c01782204007c0f01d03806c0d0190260480800f),(recBits% 11 0x69652ba554a28c517a2d4568a50ea1b43285d0aa1342283bc2780c8d90b2052ca554a28850ea18ca192322640a714c296528a494619832c640b816e2d0568ab1541f03d87a0d019c330650c81782e85c0b40c41802f0440841001f03a0700d81a02604808810),(recBits% 11 0x695d2aa534a28bd15a2943285d08a0f41a82bc4784f05e0324646c859029752ca554a28950ea1942994324640a714b29251ca30cc1923205c0b716a2d0570ad0f81ec3d0780d019c330640bc1742e0310600b8168220420800f81d03806c0d01902604808810),(recBits% 11 0x69652ba554a694517a2b4528750ca1542684507a0cf0de13c1780c8d91321640a5d4a28750c650c9191320534a614a292520a30cc194324640b816e2d45a0ae15a2b03e07a0f21e0340650c81782e05a0600bc170220420780e81c03404c09011)]
theorem table45 : correct roots z45.1 d45 k45 = true := by decide +kernel
theorem single45 : fast roots z45.1 z45.2 d45 k45 1 = true := by decide +kernel
def q45 := quick z45.1 z45.2 d45 k45 2
theorem step45_0 : (pairRows.take 40).all q45 = true := by decide +kernel
theorem step45_1 : ((pairRows.drop 40).take 40).all q45 = true := by decide +kernel
theorem step45_2 : ((pairRows.drop 40).drop 40).all q45 = true := by decide +kernel
theorem double45 : fast roots z45.1 z45.2 d45 k45 2 = true := by
  change pairRows.all q45 = true
  apply joinRows 40 step45_0
  apply joinRows 40 step45_1
  exact step45_2

theorem tray45 : OddFour.Cells.check roots z45.1 z45.2 d45 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table45 single45 double45
theorem pass45 : certifyFull roots z45.1 z45.2 d45 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray45,by decide +kernel⟩
theorem ready45 : readyFull (base roots) (OddTwo.Small.colour z45.1) z45.2 := wordFull lab tri pass45
def z46 : ℕ × Shade := ((recBits% 11 0x1c8160ac0d8084304a08409810c0980a81456845082062864c88410620831862893114220308600940900d01902a0380680c), 6)
def d46 : Data := ⟨![[(2, 1), (3, 5), (4, 7), (6, 2), (7, 0)], [(1, 0), (4, 5), (5, 4), (7, 7), (8, 8)], [(0, 8), (2, 7), (5, 1), (6, 3), (8, 4)], [(1, 2), (3, 7), (5, 3), (6, 0), (7, 5)]], ![[[20], [20, 65], [20, 264]], [[18], [34]], [[36], [36, 258]], [[34], [40], [160]]]⟩
def k46 : Cache := ![(recBits% 11 0x34b295528a3145e8b50ea1b43285d0aa1141e83505784f05e0322642c814ba9652aa2143a8650a650c899029c530a594928e514658ca1902e05b8b616a2b8568ac1541f03d8780ce1942f05d0b61681883005e0881082003e0740d81a0260480800f),(recBits% 11 0x1a574aa94d28a2f45a8a50da1942e84507a0cf11e13c1780c9190b20530a594aa94512a1942993324640a714d29852ca494828e514660cb1922dc5a8b415c2b43e07b0f41e0340670cc1782e8310600bc1702d0440841001f03a0700d81a03204c08810),(recBits% 11 0x34ae95529a5145e8b514a1942e85508a0f419e23c2782f0192323642c814c296528a2143a86328648c894e296528a494728c330658c91902e05b8ae15a2ac5507c0f41e43c0680ce1983205d0b816c2d0310600b8110210400780e81c03604c09011),(recBits% 11 0x69652ba5545e8b515a2943a86d0ba1341e83505784f05e0323642a5d4aa94510a1d43285328648c899029c530a594728c514660c81702dc5a8b415a2ac3e07b0f01a0330650c81782e85c0b60c41802f05a0881082003e0740e01b03404c09011)]
theorem table46 : correct roots z46.1 d46 k46 = true := by decide +kernel
theorem single46 : fast roots z46.1 z46.2 d46 k46 1 = true := by decide +kernel
def q46 := quick z46.1 z46.2 d46 k46 2
theorem step46_0 : (pairRows.take 40).all q46 = true := by decide +kernel
theorem step46_1 : ((pairRows.drop 40).take 40).all q46 = true := by decide +kernel
theorem step46_2 : ((pairRows.drop 40).drop 40).all q46 = true := by decide +kernel
theorem double46 : fast roots z46.1 z46.2 d46 k46 2 = true := by
  change pairRows.all q46 = true
  apply joinRows 40 step46_0
  apply joinRows 40 step46_1
  exact step46_2

theorem tray46 : OddFour.Cells.check roots z46.1 z46.2 d46 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table46 single46 double46
theorem pass46 : certifyFull roots z46.1 z46.2 d46 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray46,by decide +kernel⟩
theorem ready46 : readyFull (base roots) (OddTwo.Small.colour z46.1) z46.2 := wordFull lab tri pass46
def z47 : ℕ × Shade := ((recBits% 11 0x39072042082502a04c0880ac0d40a2a42484103205408508a09402644c48510820a410630c514624848890110184298260480640a00f), 1)
def d47 : Data := ⟨![[(1, 3), (3, 0), (4, 5), (7, 6), (8, 8)], [(3, 7), (4, 4), (5, 3), (7, 0), (8, 6)], [(2, 0), (3, 3), (5, 4), (6, 2), (8, 5)], [(0, 0), (1, 6), (2, 3), (5, 5), (6, 4)]], ![[[18], [18, 192]], [], [[260], [24, 260], [65, 260]], [[65], [66]]]⟩
def k47 : Cache := ![(recBits% 11 0x695d2aa5145e8b515a294368650ba1141e83505784f05e0324644c859029852aa5144a8750ca14ca193322640a714d296524a414728c32c650c81702dc5b0b51682b8568ac1561f03d8780ce1943205e0ba0c41802d0440841001f03a0700d81a03204808810),(recBits% 11 0x695d2aa5345e8b514a1b43285d08a0f41a82bc4784f05e0324642c814c29652aa5144a8750c650c999229c534a614b294524a414628a330658c91702dc5a8ae15a2ac5507c0f61e8340670cc1902f05c0b40c41802f05c0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0xd2ba554a28bd15a1b43285d0aa0f41a82bc4784f05e0324642c814ba9652aa254428750ca14ca192322640a614b294524a394519832c640b816e2d4570ad1562a83e07a0f01a0338660ca1782e85c0b60c01782d0440800f81d03806c0d0130240440800f),(recBits% 11 0xd2ca574aa94d28a2f4568a50ea1b43285509a1141e833c3784f05e0324644c859029852aa5144a8850ea18c9992322640a614a290518660ca1923205c0b51682b8560aa0f81ec3d0790f01a0338650c81782e85c0620bc170220420780e81c03404c09011)]
theorem table47 : correct roots z47.1 d47 k47 = true := by decide +kernel
theorem single47 : fast roots z47.1 z47.2 d47 k47 1 = true := by decide +kernel
def q47 := quick z47.1 z47.2 d47 k47 2
theorem step47_0 : (pairRows.take 40).all q47 = true := by decide +kernel
theorem step47_1 : ((pairRows.drop 40).take 40).all q47 = true := by decide +kernel
theorem step47_2 : ((pairRows.drop 40).drop 40).all q47 = true := by decide +kernel
theorem double47 : fast roots z47.1 z47.2 d47 k47 2 = true := by
  change pairRows.all q47 = true
  apply joinRows 40 step47_0
  apply joinRows 40 step47_1
  exact step47_2

theorem tray47 : OddFour.Cells.check roots z47.1 z47.2 d47 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table47 single47 double47
theorem pass47 : certifyFull roots z47.1 z47.2 d47 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray47,by decide +kernel⟩
theorem ready47 : readyFull (base roots) (OddTwo.Small.colour z47.1) z47.2 := wordFull lab tri pass47
def batch : Palette := [z44, z45, z46, z47]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready44
  · exact ready45
  · exact ready46
  · exact ready47
end EFL13M33Three.QuadNine.OddFive.Cells.Y5.B44
