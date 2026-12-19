module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0x7415438650c605409810c25112204248450820640a608c092222444082904184300508a0110218428840c418430050092120230240360540700c), 0)
def d16_0 : Data := ⟨![[(5, 8), (6, 1), (8, 5), (3, 2), (2, 3)], [(8, 3), (4, 6), (5, 2), (0, 8), (7, 1)], [(7, 8), (8, 2), (6, 7), (2, 4), (1, 6)], [(7, 3), (3, 8), (1, 4), (4, 2), (8, 1)]], ![[[40], [68], [40, 68]], [[129], [40, 129]], [[6], [132], [258]], [[18], [9, 18]]]⟩
def k16_0 : Cache := ![(recBits% 11 0x1a1d43685d0aa13422835055a8b4d692d15a0ab154aa852ea594aa94512a2143a8650a790f19e22d85a8b41572a8520a39451e83cc788ca1922dc5b0b515c2b4560a915029c5307c0f41e43c0670cc1902e85c0b61682c8580ae1582a8360680cc1903105e0b41082003e06c0d0190260480800f),(recBits% 11 0x1a1d4368650ba1341e832d35a4b4155aaa552aa14ba9652aa5143a853c878cf016c2d65a8b49682b055cab1552a8524a39461e83cc780cc1963245c0b716a2d0568ab1542a4530a50f81ec3d0780ce1983205e0ba1702c8570aa0d81a8340660c81782e05a0881001f03c0740d0190260440800f),(recBits% 11 0x1a1b42a84d08a0f4156a2d35a4b45562ab554aa54c295510a1d431e33c2780b61692d0560aa954292520a31451e83cc790f11e0330658ca1923205c0b616a2d0568ac1562a8548a814c2943e07b0f21e0340660ca1902e85c0b61682c8570ac1541a8340660c81883005e0b81682003e0740d8190240440800f),(recBits% 11 0x686d0ba1542283d06a0ab51692d1558aad5529852ea594aa89510a1d431e43c6788f09e02d85acb41582ae558aa954292520a39461e83c8788f019832c650b816e2d85a8b415a2ac550a915029c530a50f81e83c0660ca1902f05b0b21582a83606a0c81802f05a0881081e03a06c0d0190260480800f)]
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
def z17 : ℕ × Shade := ((recBits% 11 0x1d0150aa04338150260330a48490520221424844c191120c414820c114228049091120218428620c212c228440540a0120190300580a00d), 0)
def d17_0 : Data := ⟨![[(8, 3), (5, 4), (7, 5), (0, 8), (4, 1)], [(6, 1), (1, 7), (7, 3), (2, 4), (5, 5)], [(8, 7), (2, 1), (6, 6), (3, 4), (7, 8)], [(8, 2), (1, 1), (6, 3), (3, 7), (4, 4)]], ![[[17], [257], [144, 257]], [[6], [36], [6, 96]], [[132], [132, 257]], []]⟩
def k17_0 : Cache := ![(recBits% 11 0xd0ea1b43285d09a0eb4d68ad0558aad54aa8530a5d4aa94512a19429e43c4780b616b2d45a4b41582ae558aa95429251ca31451e63c8780cc1963285c0b716c2d0570ad1582a8548a714a1ec3d0790f019c330650c81702d85a0ae1581b0350660c81782e05a0881082003e0740d0190260440800f),(recBits% 11 0x1a1d4368650aa1341e835055a8b4d682ac556aa55429852aa5144a8850ca14f19e23c25b0b596a2d2560ab155292520a38f31e43c4780cb1923205b0b415a2b0550a814e2985287c0f61e83c8780d0198328640bc1742e05a0b21602b05506a0d0190310600bc1702203c06c0d0190260480880f),(recBits% 11 0x343a86d0ba1341e832d35a4b45552a9550a5d4a28850ea19429e33c2780b61692d0560ab954292520a30f41e63c8788f0198328648c81702dc5b0ae15a2b0558aa1522a0530a50f81e43c0680ce1983205d0b816c2d0590b015c2b05506c0d0198320620bc168220420800f01d03806c0c8130240440800f),(recBits% 11 0x1a1d43686508a0f419692d15a0ab1552a9530a5d4b295528a254428750ca14f21e33c2780b61692d0560ab955292518a28f31e43c4660c91902e05b0b51682b8568ac1542a4540a714c2943d0790f019c330650c81742e05a0b01582a8360680c81882f05a0881081e03a0700d81a03204c09011)]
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
def z18 : ℕ × Shade := ((recBits% 11 0x1d01506a043181501d853094848891021340a810c11802444488891020828c48890112218310610c0140258460880981281a0300380680c), 4)
def d18_0 : Data := ⟨![[(3, 1), (6, 8), (7, 2), (5, 6), (8, 0)], [(8, 6), (0, 2), (7, 0), (1, 1), (5, 7)], [(6, 0), (2, 6), (3, 3), (4, 2), (8, 7)], [(6, 2), (7, 7), (1, 3), (8, 5), (4, 6)]], ![[[40]], [[3], [34]], [[24], [68], [5, 24]], []]⟩
def k18_0 : Cache := ![(recBits% 11 0x34368650ba1542283d055a8b4d68ad0558aad54a9852ea5144a8850ca14f21e23c05b0b596a2b055cab154292520a38f21e23c0660ca1702d85a8b415c2ac550a914e2985287c0f61e83c8680ce1983285e0ba1702d0590b015c2b05506a0d01983105e0b81102104007c0f01c0360680c8130240440800f),(recBits% 11 0x1a1d43285d09a1141d6a2d35a2b41562ab552aa14c29752aa5144a8850a78cf11e13c05b0b596a2d25a0ab9562aa550a494728a3cc788f0196328648c816e2d85a8b41582a8540a714a1ec3d0790f01a0330650c81782e05b0b41642c0570aa0d8198320620c01782204007c0f01d0380640880f),(recBits% 11 0x686d0ca1742a84507a0d4156a2d25a2b41562ab552aa14c29752ca5144a8850ca14f21e33c4784b616b2d255cab14929051ca30f41e43c4660cb1923205c0b71682b8560ab1542a4540a714c2943c8780d01983205e0b816c2d0590ae1582a83606a0cc1883005a0881082003c0740e01b0240440800f),(recBits% 11 0x343a85d0aa1341e835055a6b49682ac554aa14c29752ca5144a8850a790f11e12d85acb51692b055cab14929051ca30f31e43c4780cc196328648c81702dc5a8b415c2b4558a915029c530a50f61e83c0670cc1943205d0b61682b8560aa0d81a8330640c01782e05a0880f81e03a0700d81a03204c0900f)]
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
def z19 : ℕ × Shade := ((recBits% 11 0x6a1541a810c604c08808c2984243444885082063064849010518430451091120220430840c0148248450880ac130250480680c817), 1)
def d19_0 : Data := ⟨![[(7, 2), (4, 0), (2, 7), (3, 5), (8, 6)], [(8, 4), (3, 0), (7, 3), (5, 7), (2, 5)], [(8, 8), (4, 5), (0, 6), (1, 7), (6, 4)], [(1, 4), (5, 2), (8, 5), (6, 6), (7, 7)]], ![[[136], [20, 136], [68, 136]], [[36], [40]], [], []]⟩
def k19_0 : Cache := ![(recBits% 11 0x34368650ba1542283d06a0ab5169ad2554aa54c29752aa254428750c790f19e23c2780b616a2d25a0ac1572a8524a414728c3cc790f0198328648c81702dc5a8b415c2b4560ab1542a4538a614a1f03d0780d019c3205e0ba1702c8580ae1541b0340660c81882e05a0840f81e03a0700d0190260480880f),(recBits% 11 0xd0ea1b42e84d08a0f4196a2d35a2b41562ab550a5d4aa94512a21431e43c4784f016c2d65a0ab9562a8524a414728c5147a0f21e23c0660ca16a2d0570ac1562a8538a614a1f03d87a0f019c330650bc1742e05b0b41642c0560aa0d81a8340640c41782d0420800f81e03806c0d0190260480880f),(recBits% 11 0x68750ca17426845065a8b4d692ac556aa55429852ea594aa94510a19429e33c4784b596a2d25a0ab9562aa550a414628a3d0798f0196328648c81702dc5b0b51682b8560ab1542a4540a50f81ec3d0780ce1983205e0b81682c8580aa0d81a0330620b81682203e0780e81c03404c0800f),(recBits% 11 0x1a1d43685d09a1141a82ad35a4b45682aa552aa14ba9652aa514428750c790f11e02d85a8b49682b0558aa95429251ca28f41e43c0660cb1942e05b8b61682b8568ac1522a05287c0f61e83c8780d019c330650bc1742e0590b015c2b05506c0d41a0330600bc1702d0440800f81d03806c0d01902604808810)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B16

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0x3a02a140981101d84a4248288d0920640860c9112022244083105182300510a11402484888a110218300520a21402582a0520941201802a0380680c), 3)
def d20_0 : Data := ⟨![[(2, 8), (7, 0), (5, 2), (8, 7), (0, 1)], [(6, 0), (8, 5), (4, 2), (1, 4), (7, 7)], [(5, 0), (3, 4), (4, 5), (6, 1), (8, 2)], [(3, 2), (1, 0), (6, 7), (8, 6), (2, 5)]], ![[[5], [257]], [], [[24], [72]], [[10], [72], [10, 20]]]⟩
def k20_0 : Cache := ![(recBits% 11 0x343a8650ba1541e832d45a6b49682ac556aa94c29752ca2143a853c878cf096c2d65a8b49682b055cab15529051ca31451e83cc788f0198324640b816e2d4570ad1562a8540a614a1ec3d0790f01a0330650bc1742e05b0b015c2a83606a0d0198320600bc1702d0420800f81c0340440800f),(recBits% 11 0x1a1d43285509a1141e82ad35a2b4155aaa552aa14b295528a2143a853c878cf11e12d85acb51582ae558aa94929051ca30f41e63c4780cb194324640b816e2d85a8b415c2b0550a914e2985287c0f61e43c0670ca1902f05b0b41642c05606c0d0198320620c01782e05a0881001f03c0740e01a0320440800f),(recBits% 11 0x34368650ba1542283d06a0ab5169ad15a0ab155aaa550a614ba96528a254428650a790f11e12d85a0ac1562aa550a494728c5147a0f31e2330658ca1702dc5b0b515c2b4558a915029c3e0780d019c328640bc1742d85a0b21602b03606a0d0190310600bc1682204007c0f01c0360680c8130240440800f),(recBits% 11 0x1a1d43285509a0f41a82ad45a4b45682ac556aa954a9752ca554a28850ea19429e43c6784f016b2d255caa954292518a28f41e63c8788f019832c648b616a2d0568ac1542a4540a714c2943e07b0f41e4338650c81782e85c0b41642c0570aa0d81a0310600bc170210400780e01b03404c0900f)]
theorem table20_0 : correct roots z20.1 d20_0 k20_0 = true := by decide +kernel
theorem single20_0 : fast roots z20.1 z20.2 d20_0 k20_0 1 = true := by decide +kernel
def q20_0 := quick z20.1 z20.2 d20_0 k20_0 2
theorem step20_0_0 : (pairRows.take 40).all q20_0 = true := by decide +kernel
theorem step20_0_1 : ((pairRows.drop 40).take 40).all q20_0 = true := by decide +kernel
theorem step20_0_2 : (((pairRows.drop 40).drop 40).take 40).all q20_0 = true := by decide +kernel
theorem step20_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q20_0 = true := by decide +kernel
theorem double20_0 : fast roots z20.1 z20.2 d20_0 k20_0 2 = true := by
  change pairRows.all q20_0 = true
  apply joinRows 40 step20_0_0
  apply joinRows 40 step20_0_1
  apply joinRows 40 step20_0_2
  exact step20_0_3
theorem checked20_0 : check roots z20.1 z20.2 d20_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table20_0 single20_0 double20_0
theorem pass20 : certify roots z20.1 z20.2 d20_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked20_0,Bool.and_self]
  · decide +kernel
theorem ready20 : ready (base roots) (OddTwo.Small.colour z20.1) z20.2 := word lab tri pass20
def z21 : ℕ × Shade := ((recBits% 11 0x1d03a02a0c30816909202234248190298230248490112222440838c214222043085108188308600a6124240440540a01301a0320580a00d), 8)
def d21_0 : Data := ⟨![[(2, 3), (8, 6), (4, 0), (6, 1), (7, 7)], [(8, 4), (7, 2), (5, 5), (3, 0), (1, 7)], [(6, 5), (4, 6), (1, 4), (8, 7), (0, 3)], [(3, 6), (7, 1), (2, 2), (8, 5), (6, 4)]], ![[[68], [68, 257]], [[10], [40], [10, 132]], [[18], [18, 68]], [[132], [10, 132]]]⟩
def k21_0 : Cache := ![(recBits% 11 0x68750da1942a84d08a0ab4d68ad0556aa954aa852ea594aa8850ea14f21e23c05b0b51692ac554a494728c5147a0f31e23c0660cb194324640b816e2d4570ac1562a8540a714c2943d8790f01a0338650bc1742d8590ac1541b0350680cc190310600bc1702d0440841001d03806c0d0130240440800f),(recBits% 11 0x34368650ba1341e832d45a6b41562aa550a614ba96512a2143a853c878cf09e02d85a8b49682ae558aa954292520a394628a3d0798f11983205c0b51682b4558aa1502985287a0f21e0340670cc1943205d0b816c2d0590b015c2b0550660c81882f05c0841001f03c0740e01a0320480880f),(recBits% 11 0x1a1d42e85507a0d4156a2d35a4ab155aaa552aa14c29752aa514428750a790f19e22d65a8b49582ac554a414728c3d0798f019832c650c91902e05b8b616a2d0570ad1562a8538a614a1f03d0780d019c330640ba1682c0570aa0d81a8330600b8168220420780e01b0340480800f),(recBits% 11 0xd0ea1942e85509a0f41a82ad45a4b41562ab554a5d4a289510a1cf19e23c25acb51692ae554aa14828e518a28f31e43c4780cc1963245c0b716a2d0570ad1582a8548a814e2985287c0f61e83c8680ce1943205e0ba1702d85a0b21602b85506c0d01983005e0b81102103e0740d0190260480800f)]
theorem table21_0 : correct roots z21.1 d21_0 k21_0 = true := by decide +kernel
theorem single21_0 : fast roots z21.1 z21.2 d21_0 k21_0 1 = true := by decide +kernel
def q21_0 := quick z21.1 z21.2 d21_0 k21_0 2
theorem step21_0_0 : (pairRows.take 40).all q21_0 = true := by decide +kernel
theorem step21_0_1 : ((pairRows.drop 40).take 40).all q21_0 = true := by decide +kernel
theorem step21_0_2 : (((pairRows.drop 40).drop 40).take 40).all q21_0 = true := by decide +kernel
theorem step21_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q21_0 = true := by decide +kernel
theorem double21_0 : fast roots z21.1 z21.2 d21_0 k21_0 2 = true := by
  change pairRows.all q21_0 = true
  apply joinRows 40 step21_0_0
  apply joinRows 40 step21_0_1
  apply joinRows 40 step21_0_2
  exact step21_0_3
theorem checked21_0 : check roots z21.1 z21.2 d21_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table21_0 single21_0 double21_0
theorem pass21 : certify roots z21.1 z21.2 d21_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked21_0,Bool.and_self]
  · decide +kernel
theorem ready21 : ready (base roots) (OddTwo.Small.colour z21.1) z21.2 := word lab tri pass21
def z22 : ℕ × Shade := ((recBits% 11 0xe82d0350aa0d4086702984b0848288910204244444838c01422444808a112220430520961182202804c0941201a0300580a80d), 0)
def d22_0 : Data := ⟨![[(6, 1), (3, 6), (8, 5), (5, 8), (0, 3)], [(3, 3), (6, 6), (2, 1), (7, 7), (8, 2)], [(4, 6), (8, 3), (7, 4), (6, 5), (2, 7)], [(1, 6), (5, 5), (4, 3), (8, 1), (7, 8)]], ![[[65], [65, 136]], [[68], [9, 68], [68, 136]], [[20]], [[18], [48]]]⟩
def k22_0 : Cache := ![(recBits% 11 0x1a1d43685d0aa1141a82ad45a6b4968ad0558aad5429852ea594aa94510a1d431e43c4784b616b2d4560ab9562aa51ca30f41e43c4660ca1902d85a8b415c2b0558aa14e2985287c0f61e83c0680ce198328640bc1702d85a0b01582a83606a0d01802f05a0881081f03c0700d8190240440800f),(recBits% 11 0x34368650ba1542283d06a0ab4968ad0558aa954a9852aa5144a8650a790f19e23c05b0b596a2ae550a494828e5147a0f31e23c0658ca1922e05b8b515c2b0558aa1522a0538a614a1f03d87a0f21a0338650c81782e85c0b61682c8580ae1582a83606a0cc1882f05c0881081f03c0740e0190240440800f),(recBits% 11 0x343a86d0aa1342283d055a8b4d68aac552aa14ba95528a254428650a790f11e13c05b0b49682ac554aa14928e518a28f41e63c8788cc196328648c816e2d85a0ad1582ac550a91502985287c0f61e83c8670ca1782e85c0b61642b85606c0d41a0330640c01782e05a0800f81e03806c0d0130240440800f),(recBits% 11 0x68750ca1742683d06a0ab4d68ad0556aa95429752ca554a28750ca14f21e33c4780b616b2d45a4b41582ae558aa95429051ca31451e83c0660cb1943205c0b71682b8568ac1522a0538a50f81ec3c8780d019c328640ba16c2c8580aa0d81a0330620c01782e05a0881082003a0700d81a02604808810)]
theorem table22_0 : correct roots z22.1 d22_0 k22_0 = true := by decide +kernel
theorem single22_0 : fast roots z22.1 z22.2 d22_0 k22_0 1 = true := by decide +kernel
def q22_0 := quick z22.1 z22.2 d22_0 k22_0 2
theorem step22_0_0 : (pairRows.take 40).all q22_0 = true := by decide +kernel
theorem step22_0_1 : ((pairRows.drop 40).take 40).all q22_0 = true := by decide +kernel
theorem step22_0_2 : (((pairRows.drop 40).drop 40).take 40).all q22_0 = true := by decide +kernel
theorem step22_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q22_0 = true := by decide +kernel
theorem double22_0 : fast roots z22.1 z22.2 d22_0 k22_0 2 = true := by
  change pairRows.all q22_0 = true
  apply joinRows 40 step22_0_0
  apply joinRows 40 step22_0_1
  apply joinRows 40 step22_0_2
  exact step22_0_3
theorem checked22_0 : check roots z22.1 z22.2 d22_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table22_0 single22_0 double22_0
theorem pass22 : certify roots z22.1 z22.2 d22_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked22_0,Bool.and_self]
  · decide +kernel
theorem ready22 : ready (base roots) (OddTwo.Small.colour z22.1) z22.2 := word lab tri pass22
def z23 : ℕ × Shade := ((recBits% 11 0x3a0b40d4086502a04c0880d0112124044684502a04304604c012124044c830c11402484808a10e188308600a41442582a0500940c81802c0540a00c), 5)
def d23_0 : Data := ⟨![[(8, 8), (1, 6), (7, 7), (2, 1), (5, 0)], [(3, 6), (8, 0), (7, 4), (4, 3), (1, 2)], [(4, 4), (3, 0), (5, 3), (6, 6), (8, 2)], [(7, 1), (6, 2), (2, 0), (8, 3), (0, 6)]], ![[[258], [40, 258]], [], [[48], [72], [48, 72]], [[129], [132], [68, 129]]]⟩
def k23_0 : Cache := ![(recBits% 11 0x1a1d43684d08a0f4196a2d35a2b41562ab552a614aa94512a21432853c6784f016c2d65a8b49682b0558aa94929051ca31451e63c8788f0194324640b616a2d0568ac1542a0538a60f81ec3c8780d01983205e0ba1702c0570ac1541b0350680c81883005e0b8168220400780e81a03204c0880f),(recBits% 11 0x686d0ca1542684507a0ab5168ad0558aad54a9752aa5144a8650a790f19e23c2780b616a2d2560ab9562aa550a494828c514790f11e0330658ca1922e05b8b616a2d0568ab1542a4540a714c2943e07a0f21a0330650b816c2d0590ae1541a8340660c01782e04007c0f01d03806c0d0190240440800f),(recBits% 11 0x686d0ca1742a84507a0d4156a2d35a4b45562ab554aa14ba9652aa5144a8850ca14f21e13c05b0b41582ac554aa14928e518798f119832c640b816e2d45a0ae15a2ac548a814c2943e07b0f41a0330650bc1742e05b0b21602b83606a0d01903005e0b41102103e0780e81c0360680c8130240440800f),(recBits% 11 0x68750ca1742a83d06a0ab5169ad25a2ab155aaa552a614ba8750c790f19e23c05b0b51682b055caa14828e5147a0f31e43c0660cb1943245c0b716a2d0570ad1582ac550a814e2985287c0f61e83c8780ce1943205e0ba1702d85a0b01582a83606a0d0198320600bc1682203e0780e01a03204808810)]
theorem table23_0 : correct roots z23.1 d23_0 k23_0 = true := by decide +kernel
theorem single23_0 : fast roots z23.1 z23.2 d23_0 k23_0 1 = true := by decide +kernel
def q23_0 := quick z23.1 z23.2 d23_0 k23_0 2
theorem step23_0_0 : (pairRows.take 40).all q23_0 = true := by decide +kernel
theorem step23_0_1 : ((pairRows.drop 40).take 40).all q23_0 = true := by decide +kernel
theorem step23_0_2 : (((pairRows.drop 40).drop 40).take 40).all q23_0 = true := by decide +kernel
theorem step23_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q23_0 = true := by decide +kernel
theorem double23_0 : fast roots z23.1 z23.2 d23_0 k23_0 2 = true := by
  change pairRows.all q23_0 = true
  apply joinRows 40 step23_0_0
  apply joinRows 40 step23_0_1
  apply joinRows 40 step23_0_2
  exact step23_0_3
theorem checked23_0 : check roots z23.1 z23.2 d23_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table23_0 single23_0 double23_0
theorem pass23 : certify roots z23.1 z23.2 d23_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked23_0,Bool.and_self]
  · decide +kernel
theorem ready23 : ready (base roots) (OddTwo.Small.colour z23.1) z23.2 := word lab tri pass23
def batch : Palette := [z20, z21, z22, z23]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready20
  · exact ready21
  · exact ready22
  · exact ready23
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B20

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B24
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

def z24 : ℕ × Shade := ((recBits% 11 0x6a1c3281301a02c04614c21212234228150218224448490112222410608a01262284488810c210308600a41442804808c1141502904a0640c00f), 8)
def d24_0 : Data := ⟨![[(8, 3), (7, 7), (0, 4), (6, 0), (4, 5)], [(4, 0), (5, 6), (8, 5), (2, 1), (6, 2)], [(3, 5), (7, 1), (6, 3), (8, 6), (1, 0)], [(1, 4), (3, 0), (5, 3), (7, 6), (2, 5)]], ![[[129], [144], [257]], [[48], [68]], [[10], [10, 65], [10, 129]], [[6], [10], [10, 33]]]⟩
def k24_0 : Cache := ![(recBits% 11 0xd0ea1b43285d09a10b4d682ac556aa95429852ea594a289510790f09e02d85a8b41582ac554aa14928c514798f21e23c0660cb194324640b816e2d85a8b415c2b4560aa1502985287b0f41e4338660c81742e05b0b41602b05506c0d41a0330640c41802e05a0881082003e0740d0190260480800f),(recBits% 11 0x1a1b42e85509a1141a82ad45a6b4968aac556aa954aa852ca554a289510a1d432853c6788f016b2d45a4b41562a851ca31451e63c8660ca1902e05b0b415c2b4560aa1522a05287c0f61e83c8680cc1942f05c0b61642c05706c0d41a0320600bc1702d0440800f81e03a06c0d0130240440800f),(recBits% 11 0x343285d0aa1341e835055a8b4d692d0558aad5529852ea594a289510a14f21e33c2780b616b2d2560aa954292520a28f41e63c8788f019832c650b816e2d85a8b415a2b0558aa1522a0538a60f81ec3c8680ce198328640ba1702d0590ae1582a8340660c41802f05c0840f81e03806c0d0190240440800f),(recBits% 11 0x68750da1942e84d08a0f41a82ad45a4b45562aa550a594aa94512a19429e43c6784b616b2d45a0ab1552a8524a414728c5147a0f31e23c0660cb1902dc5a8b415c2b4558a814c2943e07b0f019c330650c81782e85c0b61642b8560aa0d81a0310600bc1682103e0700d81902604808810)]
theorem table24_0 : correct roots z24.1 d24_0 k24_0 = true := by decide +kernel
theorem single24_0 : fast roots z24.1 z24.2 d24_0 k24_0 1 = true := by decide +kernel
def q24_0 := quick z24.1 z24.2 d24_0 k24_0 2
theorem step24_0_0 : (pairRows.take 40).all q24_0 = true := by decide +kernel
theorem step24_0_1 : ((pairRows.drop 40).take 40).all q24_0 = true := by decide +kernel
theorem step24_0_2 : (((pairRows.drop 40).drop 40).take 40).all q24_0 = true := by decide +kernel
theorem step24_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q24_0 = true := by decide +kernel
theorem double24_0 : fast roots z24.1 z24.2 d24_0 k24_0 2 = true := by
  change pairRows.all q24_0 = true
  apply joinRows 40 step24_0_0
  apply joinRows 40 step24_0_1
  apply joinRows 40 step24_0_2
  exact step24_0_3
theorem checked24_0 : check roots z24.1 z24.2 d24_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table24_0 single24_0 double24_0
theorem pass24 : certify roots z24.1 z24.2 d24_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked24_0,Bool.and_self]
  · decide +kernel
theorem ready24 : ready (base roots) (OddTwo.Small.colour z24.1) z24.2 := word lab tri pass24
def z25 : ℕ × Shade := ((recBits% 11 0x740e80a85506a0432863029842234248410318230244c828c3142248488901081802904a0921182202a050098128240320540a00f), 0)
def d25_0 : Data := ⟨![[(2, 1), (8, 5), (3, 3), (6, 4), (7, 6)], [(6, 5), (0, 6), (7, 7), (1, 3), (8, 2)], [(5, 4), (7, 2), (1, 7), (8, 8), (4, 3)], [(6, 3), (8, 1), (3, 4), (4, 2), (5, 5)]], ![[[132]], [[65]], [[48], [258], [6, 48]], [[24], [40], [24, 96]]]⟩
def k25_0 : Cache := ![(recBits% 11 0x343a8650aa1342283d055a6b4968ad0556aa55429752ca1d432853c4784f016c2d25a0ac1562aa524a394628a3d0798f21e23c0660cb1923205c0b716c2d4570ad1582ac550a915029c5307c0f61e4340660ca1742e05b0b41642c0570aa0d81a8320620c01702d0440841001f03a0700d0130240440800f),(recBits% 11 0xd0ca1742a84507a0ab5169ad15a0ab155aa9550a614ba95512a21429e43c6788b616b2d45a4ac1572ac554a41471e83cc790f11e032c650c91902e05b8b51682b8560ab1542a4540a714a1f03d87a0f21e0340670cc1943205e0b81682c8580ae0d81a0330620c01682003e0780e81b03204c0880f),(recBits% 11 0x343a85d09a0f41a82ad35a4b41562aa550a614ba96528a25442873c878cf11e12d85acb51692d0560ab1552a8524a414728a3c8788cc1963285c0b716a2b8568ab1522a0538a60f61e83c8780ce1983285d0b61682c0570ac1541b0350660c81883005c0b41102103c0700d81a03204c0800f),(recBits% 11 0x1a1d43685509a1141e82ad45a4b45682ac556aa55429752ca554a289510a19429e33c4784b616b2d2560ab9562aa524a39461e43c4780c91902dc5b0b51682b4560ab1542a0538a50f81e0340650c81782e05b0b415c2b05506a0cc190310600b81682204007c0f01d03806c0d0130240440800f)]
theorem table25_0 : correct roots z25.1 d25_0 k25_0 = true := by decide +kernel
theorem single25_0 : fast roots z25.1 z25.2 d25_0 k25_0 1 = true := by decide +kernel
def q25_0 := quick z25.1 z25.2 d25_0 k25_0 2
theorem step25_0_0 : (pairRows.take 40).all q25_0 = true := by decide +kernel
theorem step25_0_1 : ((pairRows.drop 40).take 40).all q25_0 = true := by decide +kernel
theorem step25_0_2 : (((pairRows.drop 40).drop 40).take 40).all q25_0 = true := by decide +kernel
theorem step25_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q25_0 = true := by decide +kernel
theorem double25_0 : fast roots z25.1 z25.2 d25_0 k25_0 2 = true := by
  change pairRows.all q25_0 = true
  apply joinRows 40 step25_0_0
  apply joinRows 40 step25_0_1
  apply joinRows 40 step25_0_2
  exact step25_0_3
theorem checked25_0 : check roots z25.1 z25.2 d25_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table25_0 single25_0 double25_0
theorem pass25 : certify roots z25.1 z25.2 d25_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked25_0,Bool.and_self]
  · decide +kernel
theorem ready25 : ready (base roots) (OddTwo.Small.colour z25.1) z25.2 := word lab tri pass25
def z26 : ℕ × Shade := ((recBits% 11 0x741681d01506a043286302203b094808450820640a608c092322430c510a0120228428840c2148280460540a4140240360540700c), 1)
def d26_0 : Data := ⟨![[(3, 3), (8, 4), (2, 7), (5, 2), (7, 8)], [(4, 6), (8, 0), (6, 5), (3, 4), (0, 7)], [(7, 5), (1, 6), (5, 0), (4, 7), (8, 2)], [(2, 0), (6, 7), (8, 5), (1, 3), (7, 4)]], ![[[132], [34, 132]], [[17], [65], [24, 65]], [[18]], [[68], [132], [3, 68]]]⟩
def k26_0 : Cache := ![(recBits% 11 0x1a1d4368650aa1141e82ad35a4b45682ab554aa54ba95510a1d432853c8788f09e02d65a8b49582ae550a494828e518a28f21e23c0660ca1922e05a8b415c2b0550a914e2983e07a0f21a0338650c81782e85c0b61682c8580ae1541b0350660c41802f05c0840f81e03a0680c8130240440800f),(recBits% 11 0x68750da1942a84507a0ab5169ad25a2ab1552a8530a5d4b295528a2143a863c878cf096c2d25a0ac1552a8520a28f41e63c8788cc1923205c0b716c2d45a0ae1582ac550a814e2985287c0f41e4340670ca1782e85c0ae1581a0330640bc1702d0440841001f03c0700d81a0320480800f),(recBits% 11 0xd0da1942a84507a0d4156a2d25a2ab155aa9530a5d4b295512a21439e43c6780b616b2d45a4b41582ae558aa954292520a31451e83c4780cc1963245c0b716a2d0570ad1542a4540a614a1e83c8780d01983285e0b41642b8560aa0d81a0320620c01782e05a0881082003c0700d81a03204c09011),(recBits% 11 0x68750ba1542684506a0ab4d692d15a0aad552a952ca554428750ca14f21e33c4780b616b2d45a0ab956292520a38f41e63c8788f019832c648c81702dc5b0b51582ac550a914e2985287c0f61e83c8780d019c3285e0b816c2c0570ac1541b0340640c41802f05c0b41102003e0740e01b03404c0800f)]
theorem table26_0 : correct roots z26.1 d26_0 k26_0 = true := by decide +kernel
theorem single26_0 : fast roots z26.1 z26.2 d26_0 k26_0 1 = true := by decide +kernel
def q26_0 := quick z26.1 z26.2 d26_0 k26_0 2
theorem step26_0_0 : (pairRows.take 40).all q26_0 = true := by decide +kernel
theorem step26_0_1 : ((pairRows.drop 40).take 40).all q26_0 = true := by decide +kernel
theorem step26_0_2 : (((pairRows.drop 40).drop 40).take 40).all q26_0 = true := by decide +kernel
theorem step26_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q26_0 = true := by decide +kernel
theorem double26_0 : fast roots z26.1 z26.2 d26_0 k26_0 2 = true := by
  change pairRows.all q26_0 = true
  apply joinRows 40 step26_0_0
  apply joinRows 40 step26_0_1
  apply joinRows 40 step26_0_2
  exact step26_0_3
theorem checked26_0 : check roots z26.1 z26.2 d26_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table26_0 single26_0 double26_0
theorem pass26 : certify roots z26.1 z26.2 d26_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked26_0,Bool.and_self]
  · decide +kernel
theorem ready26 : ready (base roots) (OddTwo.Small.colour z26.1) z26.2 := word lab tri pass26
def z27 : ℕ × Shade := ((recBits% 11 0x1d0350aa040a80d01584b0848488910a124204808911120c30c5109212224045089108188308600a2140240450560981201902e0380680c), 4)
def d27_0 : Data := ⟨![[(5, 3), (6, 2), (1, 0), (8, 1), (7, 7)], [(3, 2), (2, 1), (8, 3), (5, 5), (7, 8)], [(8, 7), (3, 3), (6, 8), (4, 0), (7, 1)], [(1, 5), (6, 7), (0, 3), (8, 8), (4, 6)]], ![[[96]], [[132]], [[24], [72]], [[3], [257], [3, 48]]]⟩
def k27_0 : Cache := ![(recBits% 11 0x343a85d0aa1341e835055a6b4968ad0556aa954aa852ea594aa94510a19429e43c65b0b51682b055cab154292520a39451e83cc790f119832c650c916e2d85a8ae15a2ac548a714c1ec3d0790f01a0338660ca1782d85a0b21602b85506c0d4198320620c01782e05a0881081e03a0700d81a0320480800f),(recBits% 11 0xd0ea1b42e85509a1141a82ad35a4b45682ab554aa54b294510a1d432853c8788f09e02d85acb51582ae558aa14929051ca31451e43c4780cc1943245c0b61682b8560ab1542a4538a50f81ec3d0790d019c3205e0ba1702d0590b015c2b0350680cc1882f05c0881082003806c0c8130240440800f),(recBits% 11 0x68750da1942e84d08a0f419692d15a0aad552a852ea594aa9450ea19429e43c2780b59682b055caa954292520a31451e83c4780cc196328640b816e2d85a8ae15a2b0558aa15029c530a50f81e8340660c81702d85a0b215c2b05506c0d4190310600bc168220420800f81e03a0700d01902604808810),(recBits% 11 0xd0ea1942e835055a6b4968ad0556aa954aa8530a5d4b295512a21432853c878cf11e02d85acb51682ae558aa149290514790f11e0330658ca1923205c0b716c2d0568ac1562a4540a614a1ec3d0780ce1943205d0b816c2c0560aa0d81a0330620c0170220420800f81d03406409812)]
theorem table27_0 : correct roots z27.1 d27_0 k27_0 = true := by decide +kernel
theorem single27_0 : fast roots z27.1 z27.2 d27_0 k27_0 1 = true := by decide +kernel
def q27_0 := quick z27.1 z27.2 d27_0 k27_0 2
theorem step27_0_0 : (pairRows.take 40).all q27_0 = true := by decide +kernel
theorem step27_0_1 : ((pairRows.drop 40).take 40).all q27_0 = true := by decide +kernel
theorem step27_0_2 : (((pairRows.drop 40).drop 40).take 40).all q27_0 = true := by decide +kernel
theorem step27_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q27_0 = true := by decide +kernel
theorem double27_0 : fast roots z27.1 z27.2 d27_0 k27_0 2 = true := by
  change pairRows.all q27_0 = true
  apply joinRows 40 step27_0_0
  apply joinRows 40 step27_0_1
  apply joinRows 40 step27_0_2
  exact step27_0_3
theorem checked27_0 : check roots z27.1 z27.2 d27_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table27_0 single27_0 double27_0
theorem pass27 : certify roots z27.1 z27.2 d27_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked27_0,Bool.and_self]
  · decide +kernel
theorem ready27 : ready (base roots) (OddTwo.Small.colour z27.1) z27.2 := word lab tri pass27
def batch : Palette := [z24, z25, z26, z27]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready24
  · exact ready25
  · exact ready26
  · exact ready27
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B24

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B28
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

def z28 : ℕ × Shade := ((recBits% 11 0xe82d0150218c0a8130160230a612c21212414428810398324444488106208308608c01402484888910c14c2484808a0ac130250340580a814), 3)
def d28_0 : Data := ⟨![[(8, 0), (2, 5), (3, 7), (1, 1), (6, 6)], [(7, 4), (6, 0), (1, 5), (0, 1), (8, 8)], [(2, 1), (7, 2), (5, 0), (4, 5), (8, 4)], [(3, 5), (4, 4), (6, 2), (8, 7), (7, 1)]], ![[[258], [5, 258]], [[3], [65], [129]], [[132]], [[72]]]⟩
def k28_0 : Cache := ![(recBits% 11 0xd0ca1742684507a0cb4d692d15a0ab155aa9550a614ba96512a2143a8650a78cf11e13c05acb49682ae558aa14828e5147a0f31e23c0660c91902dc5b0b415c2b0558aa1522a0538a614a1f03d8790d019c330640bc1702d85a0b21602b8560aa0d8198320600b8168220400780e81c03204c08810),(recBits% 11 0x1a1b42e85507a0d4156a2d35a4b45562ab554aa54c29752ca1d431e33c4780b616b2d4560ab9562a8524a28f41e63c8788f0198328648c81702dc5b0b51682b8568ab1542a4538a60f81ec3d0780ce198328640bc1742d85a0b215c2b05506a0cc1903105e0b81682204207c0e81b0340640980f),(recBits% 11 0x686d0ca1742a84507a0d4156a2d25a0ab155aaa550a614ba89510a1d429e43c6784f016b2d45a4b41582ae558aa94928e518a28f41e23c0660cb1922e05b8b515c2b4550a814c2943e0790f01a0330650bc1702d85a0b215c2a83606a0d0198320620c01782e05a0841001f03a0700d81a0260480800f),(recBits% 11 0xd0ea1942e85509a0f41a82ad35a4b4155aaa552a5d4b295528a2143a8650a790f19e13c05b0b59582ae554aa1492905187a0f21e032c650c91702dc5b0b51682b8568ab1542a4540a714a1f03d87a0d019c330640bc1742e05a0b21602a83606a0d0198310600bc170220420800f01d0360680c8130240440800f)]
theorem table28_0 : correct roots z28.1 d28_0 k28_0 = true := by decide +kernel
theorem single28_0 : fast roots z28.1 z28.2 d28_0 k28_0 1 = true := by decide +kernel
def q28_0 := quick z28.1 z28.2 d28_0 k28_0 2
theorem step28_0_0 : (pairRows.take 40).all q28_0 = true := by decide +kernel
theorem step28_0_1 : ((pairRows.drop 40).take 40).all q28_0 = true := by decide +kernel
theorem step28_0_2 : (((pairRows.drop 40).drop 40).take 40).all q28_0 = true := by decide +kernel
theorem step28_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q28_0 = true := by decide +kernel
theorem double28_0 : fast roots z28.1 z28.2 d28_0 k28_0 2 = true := by
  change pairRows.all q28_0 = true
  apply joinRows 40 step28_0_0
  apply joinRows 40 step28_0_1
  apply joinRows 40 step28_0_2
  exact step28_0_3
theorem checked28_0 : check roots z28.1 z28.2 d28_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table28_0 single28_0 double28_0
theorem pass28 : certify roots z28.1 z28.2 d28_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked28_0,Bool.and_self]
  · decide +kernel
theorem ready28 : ready (base roots) (OddTwo.Small.colour z28.1) z28.2 := word lab tri pass28
def z29 : ℕ × Shade := ((recBits% 11 0x741542a8350218c0a810c2984a23420819021823004849011220e30c5008910c214310610a41402484808c098128240360540a00c), 0)
def d29_0 : Data := ⟨![[(7, 7), (0, 2), (4, 1), (2, 6), (8, 3)], [(8, 6), (5, 7), (6, 2), (7, 3), (1, 4)], [(4, 2), (5, 3), (8, 1), (2, 7), (3, 5)], [(6, 1), (3, 4), (1, 7), (7, 2), (8, 8)]], ![[[5], [132]], [[34]], [[20], [40], [20, 40]], [[136], [3, 136]]]⟩
def k29_0 : Cache := ![(recBits% 11 0x1a1b43285d0aa1141e82ad45a6b45562ab554aa54c295512a21439e43c6788f09e02d65a8b49682b0558aa954292520a39451e83cc788f019832c648c81702d85a8b415c2b4560aa15229c5287c0f21e0340650c81742d85a0b21602a83606a0d0198320620c01782204007c0f01b03204c0900f),(recBits% 11 0xd0da1942e84d08a0f4196a2d25a2b41562aa552aa14c29652aa5144a8750ca14f21e33c05b0b49682ae554aa149290518a28f41e63c8780cc196328640b816e2d85a0ad1542a4540a70f81ec3d0790d019c330650c81702d85a0b015c2b05506a0d0198320620c01782d0420800f81e03a06c0d0190240440800f),(recBits% 11 0x686d0ba1542684506a0ab5169ad25a2aad552a9550a614aa94510a1d432853c6788f016b2d45a0ac1562aa550a494828e518a28f41e63c8658c81702d85a0ae15a2b0548a814e2943d87a0f21983285e0ba1702c8580ae1581a8340660c81782e05a0881001f03c0740d8190260480800f),(recBits% 11 0x343685d0aa1141e835055a8b4968ad0554aa14c29652aa2543a8650a790f19e23c25b0b596a2b055cab14828e518798f21e23c0660cb1942e05b8b616a2d0570ab1542a4540a714c2943e07b0f41e0340670cc1943205e0ba16c2d0590b015c2a83606a0c81883005a0840f81e03a0700d81a03204c09010)]
theorem table29_0 : correct roots z29.1 d29_0 k29_0 = true := by decide +kernel
theorem single29_0 : fast roots z29.1 z29.2 d29_0 k29_0 1 = true := by decide +kernel
def q29_0 := quick z29.1 z29.2 d29_0 k29_0 2
theorem step29_0_0 : (pairRows.take 40).all q29_0 = true := by decide +kernel
theorem step29_0_1 : ((pairRows.drop 40).take 40).all q29_0 = true := by decide +kernel
theorem step29_0_2 : (((pairRows.drop 40).drop 40).take 40).all q29_0 = true := by decide +kernel
theorem step29_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q29_0 = true := by decide +kernel
theorem double29_0 : fast roots z29.1 z29.2 d29_0 k29_0 2 = true := by
  change pairRows.all q29_0 = true
  apply joinRows 40 step29_0_0
  apply joinRows 40 step29_0_1
  apply joinRows 40 step29_0_2
  exact step29_0_3
theorem checked29_0 : check roots z29.1 z29.2 d29_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table29_0 single29_0 double29_0
theorem pass29 : certify roots z29.1 z29.2 d29_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked29_0,Bool.and_self]
  · decide +kernel
theorem ready29 : ready (base roots) (OddTwo.Small.colour z29.1) z29.2 := word lab tri pass29
def z30 : ℕ × Shade := ((recBits% 11 0x7405428650c202b096108890921142081902181240448888c31222404508610a210310610a21282484808a110148270360500700d), 0)
def d30_0 : Data := ⟨![[(7, 8), (6, 5), (8, 3), (0, 4), (5, 6)], [(8, 8), (6, 7), (4, 1), (1, 5), (7, 2)], [(1, 1), (5, 5), (3, 7), (2, 4), (8, 6)], [(3, 3), (6, 8), (7, 6), (8, 7), (4, 5)]], ![[[129], [36, 129]], [[18], [18, 257]], [[34], [24, 34]], [[24]]]⟩
def k30_0 : Cache := ![(recBits% 11 0xd0ea1b42e85509a0d4156a2d35a4b45562aa552a614ba9652aa25439e33c4780b616b2d45a0ab9562a8524a39451e63c8788cb194324640b716a2d0560ab15429c530a50f61e83c8780d019c330650c81782e85c0b61682c8560aa0d81a8340660c81882f05c0881082003e0740d81a0320440800f),(recBits% 11 0xd0ea1942e84507a0cb4d68ad0556aa954aa852ea594a28750ca14f19e23c05b0b59682b055cab154292520a39451e83cc788cc196328648c81702dc5b0b51682b8560ab1542a4540a714a1f03d8790f019c328640bc1682c8580ac1541a0330640c41802f05c0881001f03a0700d0190260440800f),(recBits% 11 0x34368650ba1141e835055a8b4d692d15a0ab154aa8530a554a289510a1d429e43c6788f016c2d65a4ab1552a8524a414728c5147a0f31e43c0660cb1902e05b0b415c2b0548a814a1ec3c8780d0198328640bc1742d8590b015c2b05506c0d4198310600b81682204007c0e81b03404808810),(recBits% 11 0x68750ca1742a84d07a0d41569ad15a0ab155aa9530a554a28850ca14f21e33c4780b616b2d4560ab954292520a39451e63c8780cc196328648b816e2d85a8ae15a2b0558aa15229c530a50f61e4338660ca1902e05b0b41602b85606c0d41a0330620c0178220420800f01d03806c0d0190260480800f)]
theorem table30_0 : correct roots z30.1 d30_0 k30_0 = true := by decide +kernel
theorem single30_0 : fast roots z30.1 z30.2 d30_0 k30_0 1 = true := by decide +kernel
def q30_0 := quick z30.1 z30.2 d30_0 k30_0 2
theorem step30_0_0 : (pairRows.take 40).all q30_0 = true := by decide +kernel
theorem step30_0_1 : ((pairRows.drop 40).take 40).all q30_0 = true := by decide +kernel
theorem step30_0_2 : (((pairRows.drop 40).drop 40).take 40).all q30_0 = true := by decide +kernel
theorem step30_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q30_0 = true := by decide +kernel
theorem double30_0 : fast roots z30.1 z30.2 d30_0 k30_0 2 = true := by
  change pairRows.all q30_0 = true
  apply joinRows 40 step30_0_0
  apply joinRows 40 step30_0_1
  apply joinRows 40 step30_0_2
  exact step30_0_3
theorem checked30_0 : check roots z30.1 z30.2 d30_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table30_0 single30_0 double30_0
theorem pass30 : certify roots z30.1 z30.2 d30_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked30_0,Bool.and_self]
  · decide +kernel
theorem ready30 : ready (base roots) (OddTwo.Small.colour z30.1) z30.2 := word lab tri pass30
def z31 : ℕ × Shade := ((recBits% 11 0x741542a830ca1840961090920a4044284d0320530644483105208308600a214224848890112220420610c012c2282a0520a01381a02a0500700c), 2)
def d31_0 : Data := ⟨![[(6, 3), (7, 5), (3, 1), (0, 4), (8, 7)], [(4, 4), (1, 0), (8, 1), (6, 5), (7, 3)], [(5, 0), (2, 6), (6, 4), (4, 1), (8, 8)], [(2, 1), (7, 0), (8, 3), (3, 4), (1, 6)]], ![[[65]], [], [[20], [96], [20, 96]], [[6], [6, 257]]]⟩
def k31_0 : Cache := ![(recBits% 11 0xd0da1942e85507a0d41569ad25a0ab155aa8530a5d4b294512a1d429e43c6788f096c2d65a4ac1572ac554a39461e83cc790f019832c648c816e2d85a8b415c2b4560ab1522985287c0f61e4340670cc1943205e0ba1702d85a0b215c2b05506a0cc1903105c0b41102003e0780e81b03404c0880f),(recBits% 11 0x1a1d43685509a1141569ad25a2aad552a9550a5d4b295528a2143a8650a790f11e13c05b0b51682b0558aa95429251ca31451e83c8788cc196328648c81702dc5b0b51682b4560aa1522a0530a50f61e83c8680ce1982f05d0b81642c0570ac0d81a8340640c41802f05c0b4110210400700d81a03204c0880f),(recBits% 11 0xd0da1942e85508a0f4196a2d25a2b41562ab554aa55429752ca5144a8850ea14f19e12d85acb49582ae550a494828c5147a0f21e2330658ca1702dc5b0ae15a2b0558a914e2983e07a0f21e0340660b816c2d0590ae1582a83606a0d0198320600bc1702d0440840f01d03806c0c8130240440800f),(recBits% 11 0x686d0ba15426845055a8b4d692d0558aa95429852ea594428750a790f19e23c2780b616a2d0560ab9562aa524a414728c5147a0f31e43c4780ca1923205c0b716c2d4568ab1542a4540a714c1f03c8780d019c3305d0b816c2d0590b015c2b0550680cc1903105e0b81682003e0740e01a0240440800f)]
theorem table31_0 : correct roots z31.1 d31_0 k31_0 = true := by decide +kernel
theorem single31_0 : fast roots z31.1 z31.2 d31_0 k31_0 1 = true := by decide +kernel
def q31_0 := quick z31.1 z31.2 d31_0 k31_0 2
theorem step31_0_0 : (pairRows.take 40).all q31_0 = true := by decide +kernel
theorem step31_0_1 : ((pairRows.drop 40).take 40).all q31_0 = true := by decide +kernel
theorem step31_0_2 : (((pairRows.drop 40).drop 40).take 40).all q31_0 = true := by decide +kernel
theorem step31_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q31_0 = true := by decide +kernel
theorem double31_0 : fast roots z31.1 z31.2 d31_0 k31_0 2 = true := by
  change pairRows.all q31_0 = true
  apply joinRows 40 step31_0_0
  apply joinRows 40 step31_0_1
  apply joinRows 40 step31_0_2
  exact step31_0_3
theorem checked31_0 : check roots z31.1 z31.2 d31_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table31_0 single31_0 double31_0
theorem pass31 : certify roots z31.1 z31.2 d31_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked31_0,Bool.and_self]
  · decide +kernel
theorem ready31 : ready (base roots) (OddTwo.Small.colour z31.1) z31.2 := word lab tri pass31
def batch : Palette := [z28, z29, z30, z31]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready28
  · exact ready29
  · exact ready30
  · exact ready31
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B28
