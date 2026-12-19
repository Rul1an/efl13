module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B32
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

def z32 : ℕ × Shade := ((recBits% 11 0x35021943181501d8530961090d1021240a810c1123224440828c218028450091116218428840c2148288500921202304504c0600700c), 4)
def d32_0 : Data := ⟨![[(6, 6), (1, 2), (4, 0), (8, 3), (7, 5)], [(2, 8), (6, 0), (7, 6), (5, 1), (8, 5)], [(8, 7), (2, 3), (7, 2), (3, 5), (5, 6)], [(1, 6), (3, 7), (8, 2), (0, 1), (6, 3)]], ![[[18], [18, 68]], [[68], [68, 136]], [[36], [40]], [[65], [10, 65]]]⟩
def k32_0 : Cache := ![(recBits% 11 0x68750ca1542683d06a0ab4d68ad0556aa954aa852ea594aa9450ea19429e43c6788f096c2d65a8b49572ac554a494828e3cc788f0198328648c81702dc5b0b415c2b4560aa1522a0538a614a1f03d8780d019c328640bc1682c8580ac0d81a8320620c01782e05a0881082003c0740e01a0320480880f),(recBits% 11 0x686d0ca1742a84507a0cb5169ad1558aa55429852ea5544a8850ca14f21e23c05b0b596a2ae558a494828e514790f11e0330650c91902e05b0b515c2b0558a914e2985287c0f61e83c8780d019c330650bc1742e05b0b41642c0560aa0d81a8340640c41802f05c0b41102003e0740e01b0240440800f),(recBits% 11 0x1a1d4368650ba1342283d065a8b4d68ad0558aa55429852ea5144a8850a78cf11e13c05b0b51692d0560ab154292520a31451e43c4780ca1902dc5a0ad1582ac550a814e2983e0790f01a0338660bc1742e05a0b015c2b05506c0d0198320620bc1702d0440841001e03a0700d8190260440800f),(recBits% 11 0x343a86d0ba1341a82ad45a6b4968ad0558aa95429852ea594aa9450ea19429e33c4784f016b2d45a0ab9562aa550a31451e83cc790f11e032c650c81702dc5a8b415c2b4560ab15229c5287c0f61e0340670cc1902e85c0b61642b85606c0d41a03105e0b41102003e0740d81a03204c08810)]
theorem table32_0 : correct roots z32.1 d32_0 k32_0 = true := by decide +kernel
theorem single32_0 : fast roots z32.1 z32.2 d32_0 k32_0 1 = true := by decide +kernel
def q32_0 := quick z32.1 z32.2 d32_0 k32_0 2
theorem step32_0_0 : (pairRows.take 40).all q32_0 = true := by decide +kernel
theorem step32_0_1 : ((pairRows.drop 40).take 40).all q32_0 = true := by decide +kernel
theorem step32_0_2 : (((pairRows.drop 40).drop 40).take 40).all q32_0 = true := by decide +kernel
theorem step32_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q32_0 = true := by decide +kernel
theorem double32_0 : fast roots z32.1 z32.2 d32_0 k32_0 2 = true := by
  change pairRows.all q32_0 = true
  apply joinRows 40 step32_0_0
  apply joinRows 40 step32_0_1
  apply joinRows 40 step32_0_2
  exact step32_0_3
theorem checked32_0 : check roots z32.1 z32.2 d32_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table32_0 single32_0 double32_0
theorem pass32 : certify roots z32.1 z32.2 d32_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked32_0,Bool.and_self]
  · decide +kernel
theorem ready32 : ready (base roots) (OddTwo.Small.colour z32.1) z32.2 := word lab tri pass32
def z33 : ℕ × Shade := ((recBits% 11 0x3a02a15418650c61840a80b01184b0848288910a1340c608c012122430c5108910c214300510a01282404608a110130240340640a80f), 6)
def d33_0 : Data := ⟨![[(4, 4), (7, 7), (8, 8), (3, 3), (6, 1)], [(5, 3), (7, 0), (8, 2), (1, 1), (6, 7)], [(5, 7), (3, 8), (7, 5), (8, 0), (0, 1)], [(2, 1), (1, 7), (4, 0), (6, 8), (8, 5)]], ![[[24], [24, 132]], [[34], [34, 65]], [[9], [9, 36]], [[18], [18, 68], [18, 132]]]⟩
def k33_0 : Cache := ![(recBits% 11 0x343a86d0ba1341a82ad45a6b49562aa550a614ba94512a21439e33c4784f016a2d25a0ab9562aa520a394628a3d0798f1198328648b816e2d85a8b415c2b4560ab1542a4540a714c2943d0790d01983285e0ba1702d8590b015c1b0340660c81882f05c0b41102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x343a85d0aa13422832d45a6b41562ab554aa14c29752ca5144a8850ea14f19e23c25acb49682ae558aa95429051ca28f41e63c8788cc196328648b816e2d8570ab1522a0538a60f81e83c8780d019c330650bc1702d85a0b015c2b05506c0d0190310600bc1702d0440800f81e03a0700d0190260440800f),(recBits% 11 0x343a8650ba1541e835055a8b4d68ad0558aad5429852ea514428650a790f19e12d85acb51682b055cab1552a851ca31451e83cc790cc1963285c0b616a2b8568ac1562a0538a60f61e83c0680ce198328640bc1742d85a0b015c2b0360680c81802d0440841001f03c0700d81a0320480880f),(recBits% 11 0xd0da1942a84507a0d4156a2d35a2b41562ab554aa55429852ca5544a8850ea19429e23c2780b616a2d25a0ac1562aa524a31451e83c4780cc196328648c81702dc5a8ae15a2b0550a915029c530a50f81ec3c8680ce1942e85a0b21602a83606a0c81802f05c0b4110210400740e01b03404c0880f)]
theorem table33_0 : correct roots z33.1 d33_0 k33_0 = true := by decide +kernel
theorem single33_0 : fast roots z33.1 z33.2 d33_0 k33_0 1 = true := by decide +kernel
def q33_0 := quick z33.1 z33.2 d33_0 k33_0 2
theorem step33_0_0 : (pairRows.take 40).all q33_0 = true := by decide +kernel
theorem step33_0_1 : ((pairRows.drop 40).take 40).all q33_0 = true := by decide +kernel
theorem step33_0_2 : (((pairRows.drop 40).drop 40).take 40).all q33_0 = true := by decide +kernel
theorem step33_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q33_0 = true := by decide +kernel
theorem double33_0 : fast roots z33.1 z33.2 d33_0 k33_0 2 = true := by
  change pairRows.all q33_0 = true
  apply joinRows 40 step33_0_0
  apply joinRows 40 step33_0_1
  apply joinRows 40 step33_0_2
  exact step33_0_3
theorem checked33_0 : check roots z33.1 z33.2 d33_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table33_0 single33_0 double33_0
theorem pass33 : certify roots z33.1 z33.2 d33_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked33_0,Bool.and_self]
  · decide +kernel
theorem ready33 : ready (base roots) (OddTwo.Small.colour z33.1) z33.2 := word lab tri pass33
def z34 : ℕ × Shade := ((recBits% 11 0x1d0350aa0c32816c25842434448850820640860090912220418610c01462284488810c214300520a2140228440540a0130250480640b80c), 1)
def d34_0 : Data := ⟨![[(8, 3), (0, 2), (1, 4), (6, 0), (7, 7)], [(5, 3), (6, 8), (7, 0), (8, 5), (4, 4)], [(5, 4), (3, 3), (4, 2), (2, 6), (8, 7)], [(6, 7), (2, 3), (7, 4), (1, 6), (3, 0)]], ![[[65], [257], [34, 257]], [[48], [144]], [[20], [20, 40]], [[136], [20, 136], [68, 136]]]⟩
def k34_0 : Cache := ![(recBits% 11 0x68750da1742683ad35a4b45682ab554aa55429752ca554a28850ea14f21e23c2780b616a2d0560ab1552a8524a28f41e63c8788f019832c650c91902e05b0b51682b4558aa1522a0538a50f81ec3d0790f019c330650c81782d85a0b21602b83606a0cc1903005e0b41102103c0740e01b03204c0900f),(recBits% 11 0xd0ea1942a84d06a0ab4d682ac556aa55429852ea554a28950ca14f21e33c45b0b596a2d0560ab15429051ca28f21e2330658ca1702dc5a8ae15a2b0558a915029c5307b0f41e43c0670cc1943205d0b61682c0570ac0d81a0330640c41802f05c0b41102104007c0f01d03806c0c8130240440800f),(recBits% 11 0xd0da1942e85508a0f41a82ad45a6b45682ac554aa14c29652aa5144a8850ea19429e43c6788f096c2d65a0ac1562aa550a494828e5187a0f31e2330658ca1702d85a8ad1582ac548a714c1f03d8780ca1902f05d0b61682c8580aa0d81a8340640c01782d04407c0f01d0360680c8130240440800f),(recBits% 11 0x1a1d43285d0aa1141e835055a8b4d68ad0552aa14c297528a254428650a790f19e23c25acb51692b055cab1492905187a0f31e43c4780cb194324640b716c2d0570ac1562a4538a614a1ec3d0790f01a0338660b816c2d0590b015c2a8340660c81802f05c0881001e03a0700d8190260440800f)]
theorem table34_0 : correct roots z34.1 d34_0 k34_0 = true := by decide +kernel
theorem single34_0 : fast roots z34.1 z34.2 d34_0 k34_0 1 = true := by decide +kernel
def q34_0 := quick z34.1 z34.2 d34_0 k34_0 2
theorem step34_0_0 : (pairRows.take 40).all q34_0 = true := by decide +kernel
theorem step34_0_1 : ((pairRows.drop 40).take 40).all q34_0 = true := by decide +kernel
theorem step34_0_2 : (((pairRows.drop 40).drop 40).take 40).all q34_0 = true := by decide +kernel
theorem step34_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q34_0 = true := by decide +kernel
theorem double34_0 : fast roots z34.1 z34.2 d34_0 k34_0 2 = true := by
  change pairRows.all q34_0 = true
  apply joinRows 40 step34_0_0
  apply joinRows 40 step34_0_1
  apply joinRows 40 step34_0_2
  exact step34_0_3
theorem checked34_0 : check roots z34.1 z34.2 d34_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table34_0 single34_0 double34_0
theorem pass34 : certify roots z34.1 z34.2 d34_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked34_0,Bool.and_self]
  · decide +kernel
theorem ready34 : ready (base roots) (OddTwo.Small.colour z34.1) z34.2 := word lab tri pass34
def z35 : ℕ × Shade := ((recBits% 11 0x1d03a02a154086502a04c0761290920a40424845032042464488891020a410610c114024c4508610a2103084b0880a81482804c0940c015), 0)
def d35_0 : Data := ⟨![[(4, 3), (1, 5), (7, 8), (6, 4), (5, 2)], [(8, 2), (5, 5), (7, 4), (1, 3), (6, 1)], [(8, 1), (2, 3), (6, 6), (3, 5), (4, 4)], [(7, 1), (0, 4), (2, 5), (8, 7), (3, 3)]], ![[[18], [34], [34, 144]], [[34]], [], [[129], [10, 129]]]⟩
def k35_0 : Cache := ![(recBits% 11 0xd0ea1b43285509a1141a82ad45a6b45562ab552aa14c29752aa5144a8850a788f09e02d85a4b41582ac554aa14928e518798f21e232c650c91902dc5a8b41582a8540a714c2943d87a0f21a0338660ca1782e8590b015c2b03606a0d0190310600bc1702d0440841001e03806c0d0190260480880f),(recBits% 11 0x68750ca1742684507a0cb5169ad15a0ab155aa9550a614ba95528a25442853c6788f016b2d45a4b41572ac554aa14728c5147a0f31e43c0658ca1902e05b8b61682b8550a915029c5287c0f61e83c8680ce198328640bc1702d85a0b015c2b05506c0d0198320620c01782e05a0800f81e03a0700d81a0260440800f),(recBits% 11 0x68750da1742684507a0cb4d692d15a0ab1552a9550a614ba94512a1d432853c878cf09e02d85a4b41582ae550a494828a3cc788f0198328648b816e2d85a0ad1582ac550a915029c530a50f41e43c0670cc1902e85c0b61682c0570ac0d81a0330640c41702d0440841001d03806c0c8130240440800f),(recBits% 11 0x1a1d43285d0aa1341e82ad45a4b4555aaa552a614ba95512a20f21e33c4784f016b2d45a4b41582aa550a414728a3d0798f21e23c0658ca1922e05b8b51682b8568ac1542a4538a50f61e83c8780d019c328640bc1742e05b0b41642c0570680cc1903005e0b41102103e0740e0190260480880f)]
theorem table35_0 : correct roots z35.1 d35_0 k35_0 = true := by decide +kernel
theorem single35_0 : fast roots z35.1 z35.2 d35_0 k35_0 1 = true := by decide +kernel
def q35_0 := quick z35.1 z35.2 d35_0 k35_0 2
theorem step35_0_0 : (pairRows.take 40).all q35_0 = true := by decide +kernel
theorem step35_0_1 : ((pairRows.drop 40).take 40).all q35_0 = true := by decide +kernel
theorem step35_0_2 : (((pairRows.drop 40).drop 40).take 40).all q35_0 = true := by decide +kernel
theorem step35_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q35_0 = true := by decide +kernel
theorem double35_0 : fast roots z35.1 z35.2 d35_0 k35_0 2 = true := by
  change pairRows.all q35_0 = true
  apply joinRows 40 step35_0_0
  apply joinRows 40 step35_0_1
  apply joinRows 40 step35_0_2
  exact step35_0_3
theorem checked35_0 : check roots z35.1 z35.2 d35_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table35_0 single35_0 double35_0
theorem pass35 : certify roots z35.1 z35.2 d35_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked35_0,Bool.and_self]
  · decide +kernel
theorem ready35 : ready (base roots) (OddTwo.Small.colour z35.1) z35.2 := word lab tri pass35
def batch : Palette := [z32, z33, z34, z35]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready32
  · exact ready33
  · exact ready34
  · exact ready35
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B32

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B36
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

def z36 : ℕ × Shade := ((recBits% 11 0x1d030ca18c0a808c2984b08484885102133004888911020a410608c014428450092116218428620c01402504908e0a01281602a0500700c), 1)
def d36_0 : Data := ⟨![[(7, 5), (2, 3), (6, 2), (8, 8), (5, 0)], [(5, 5), (7, 6), (8, 3), (4, 2), (6, 8)], [(4, 7), (3, 0), (8, 5), (1, 3), (2, 2)], [(8, 7), (0, 4), (3, 8), (6, 6), (1, 2)]], ![[[68], [132], [34, 68]], [[48], [48, 132]], [[6], [24], [6, 24]], [[9], [72], [258]]]⟩
def k36_0 : Cache := ![(recBits% 11 0x68750ca1742a84d07a0d4156a2d35a4b45562ab554a614b28850ea18f19e13c05b0b59692d0560ab949290514798f21e032c650c91902dc5b0b41582ac550a814e2985287c0f61e83c8680ce1983205e0ba1702d85a0b215c2b05506c0d41a0330640c41802e05a0841001e03a0700d81902604808810),(recBits% 11 0x68750da1742a84d08a0d4156a2d25a0ab155aa852ea594a289510a1d429e33c4784b596a2d25a0ab9562aa520a31451e83c4660cb1943245c0b716c2d4568ac1562a4540a70f81e83c8680cc1943205e0b81682b8560aa0d81a8340660c81882f05c0b41102104007c0f01d03806c0d01902604808810),(recBits% 11 0x343a85d0aa13422835055a8b4d692d1558aa95429752ca554a289510a1d429e43c6788f09e02d85acb51682ae554aa14928e518a28f41e43c4660cb1942dc5b0b51682b8560ab1542a4540a714c2943e07b0ce1983285e0b816c2c8580ae1581b0340640c01782d0400780e01b03404c0800f),(recBits% 11 0x686d0ca1342283ad45a6b49682ac556aa55429852ea554a289510a1d429e43c4784f016c2d0560ab1552a8524a39451e83cc790f11e0330658c91702dc5b0b415a2ac550a914e2943e07b0f21e0340670cc1943205c0b61682c8580aa0d4198320600b41082003e0780e81c0360480880f)]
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
def z37 : ℕ × Shade := ((recBits% 11 0xe82d03a02a0d408650c604b0b480885032043024808911020c414610c1142280498860a41282404505409c0c01602a0500680c), 0)
def d37_0 : Data := ⟨![[(5, 1), (2, 3), (6, 7), (8, 5), (7, 4)], [(1, 6), (6, 4), (8, 8), (5, 5), (4, 7)], [(7, 3), (3, 7), (8, 4), (0, 1), (2, 2)], [(3, 5), (7, 6), (4, 8), (8, 1), (1, 7)]], ![[[68], [33, 68], [68, 144]], [[18], [48]], [[5], [136], [33, 136]], [[18], [144], [10, 144]]]⟩
def k37_0 : Cache := ![(recBits% 11 0x68750ca1742a84d07a0d41569ad25a2aad552a9550a5d4b29450ea19429e43c6784b616b2d2560aa149290518a28f41e63c8788cc1963285c0b716c2b8568ac1562a0538a60f81ec3d0790f019c330640bc1702d85a0b21602b8560aa0d41a0330640c41802f05c0b4110210400740e0190260480880f),(recBits% 11 0xd0ea1b42e84d08a0d41569ad25a2b41562ab554aa55429852ea594aa94512a1d432853c8788f016c2d65a8b41582ac550a494828e3c8788cc194324640b816a2d0570ac1562a4538a50f61e83c8780ce1983205c0b61602b8560aa0d81a8340620c01702d0440841001f03806c0d01902604808810),(recBits% 11 0xd0da1742a84d06a0ab51692d1556aa94ba9652aa2543a863c6788f09e02d85a8b41572ac554aa14928e518a28f41e63c8788f019832c650b716c2d45a0ae15a2b0558aa1522985287c0f61e83c0670ca1902f05d0b816c2d0570ac1541b0350640c41782d04007c0f01b03204c08810),(recBits% 11 0xd0ca1742a84d07a0d4156a2d0558aad5529852ea594a289510a1cf21e33c4784f016c2d45a4ac1572ac554a494828e5147a0f31e0330658ca1922e05b8b51682b4560ab1542a4540a714c2943e07b0f21a0338650c81742d8590b01582a8350680cc1883005c0800f81e03806c0d0190240440800f)]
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
def z38 : ℕ × Shade := ((recBits% 11 0x1d0350aa0c3080b011842224248450320430260091120226414610a21422804508810e184300520a0124230450880ac0d0190300580700d), 0)
def d38_0 : Data := ⟨![[(1, 4), (7, 3), (5, 6), (8, 5), (6, 7)], [(8, 7), (7, 8), (3, 2), (5, 1), (1, 3)], [(6, 4), (2, 3), (8, 8), (3, 6), (4, 1)], [(0, 1), (8, 4), (7, 7), (4, 8), (2, 2)]], ![[[34], [96]], [[10], [40]], [[24], [68], [24, 68]], [[5], [17]]]⟩
def k38_0 : Cache := ![(recBits% 11 0x343a8650ba1341e82ad45a6b49682ac556aa94c297528a2543a853c6780b51692d055cab1552a8520a394628a3d0798f1196324640b816e2d45a0ae1562a4540a614a1f03d87a0f01a0330650c81782e85c0b61602b8560aa0d81a8340660c41802f05c0b41082003e0740e01b03404c09010),(recBits% 11 0xd0da1942e84507a0cb5169ad25a0ab155aa8530a5d4b294512a2143a853c4784f016c2d65a4b41582ae558aa149290518a28f41e43c4780cc1922e05b0b51682b0558aa15229c5287b0f21e0340670cc1943205d0b61682c8580ae1581a8320620c01702d0420800f81d03806c0d0190240440800f),(recBits% 11 0xd0ea1b42e85509a1141569ad25a2b41562aa552a614b294512a2143a8650a790f19e22d85a8b49582ae524a414728c3cc790f1198328648c81702dc5b0b415c2b4560ab1542a4540a614a1e83c0670cc1902e85c0b61682c0570ac1541b0330640c41782e05a0881082003c0740e01b0260440800f),(recBits% 11 0x343a86d0ca15426845075a8b45682ac556aa14ba95528a25442863c878cf11e13c05b0b596a2d25a0ab1552a8520a39461e83c8780cc196324640b716c2d45a0ae15a2b0558aa15229c5307c0f41e43c0660ca1902e05b0b41642b0360680cc190310600bc1702103e0780e01b02604808810)]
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
def z39 : ℕ × Shade := ((recBits% 11 0xe80a85506a043281502603404614c2120a40442819029822404488890718430449090112220428630a2120150290500941201b02c0540a00e), 6)
def d39_0 : Data := ⟨![[(8, 3), (4, 4), (0, 1), (5, 8), (7, 7)], [(6, 0), (1, 2), (2, 1), (5, 7), (8, 8)], [(3, 5), (8, 2), (1, 0), (7, 8), (6, 3)], [(7, 4), (6, 2), (8, 0), (2, 3), (4, 5)]], ![[[144], [33, 144], [65, 144]], [[6], [6, 40], [6, 96]], [[136], [34, 136]], [[20], [132], [144]]]⟩
def k39_0 : Cache := ![(recBits% 11 0x68750da1942e84d08a0cb4d692ab554aa55429752ca554a28850ca14f21e23c05b0b59692d0560ab9562aa550a494628a3d0790f0198328648c81702d85a8b415c2b0558a914c2943e07a0f01a0338660c81782e85a0b21602a8350680cc190310600b81102003e0780e01a03204c0900f),(recBits% 11 0x34368650aa1141e835055a8b4d692d15a0ab155aaa550a614ba95512a2143a8650a790f11e12d85acb49582ae554a414728c3d0790f11e0330650c91702d45a0ae1582a8548a714a1ec3d0790f01a0338640bc1742d0590b015c2b0360680c81883005e0b81682103c0740d0190260480880f),(recBits% 11 0x1a1d43685509a1141d692d15a0ab15529852aa5144a8750ca14f19e23c2780b596a2d255cab1552a851ca31451e83cc790f11e0330658c91702dc5b0b515a2ac550a915029c5287c0f41e4340670cc1902f05d0b61682c8580ac1541b0350660c01782e04407c0f01d03806c0d0190260480800f),(recBits% 11 0xd0ea1b42e85508a0d415692d1558aad5529852aa254428750c790f19e22d85acb51682b0558aa14929051ca28f31e43c4780cc196324640b616a2d0570ac1562a8548a814e2943d87a0f21e0330640ba1702d85a0b01582a83606a0d0198320620bc1702d0440800f81e03a06c0d01902604808810)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B36

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B40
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

def z40 : ℕ × Shade := ((recBits% 11 0x740d438650c204c08808c212124148088902a04304604909202224188290418028c49091120218420620c21442804a08a0a8148280360580700d), 3)
def d40_0 : Data := ⟨![[(5, 4), (7, 5), (8, 0), (1, 2), (0, 8)], [(2, 1), (3, 2), (8, 4), (6, 5), (7, 6)], [(6, 0), (3, 1), (2, 6), (8, 7), (4, 5)], [(1, 5), (4, 0), (7, 8), (6, 4), (8, 6)]], ![[[33], [34]], [[68], [136], [68, 136]], [[24], [24, 65]], [[18]]]⟩
def k40_0 : Cache := ![(recBits% 11 0x343a85d0aa1141a82ad45a6b49682ac556aa94c297528a2143a853c878cf11e12d85acb51692d0560ab1552a8520a394628a3d0798f21e232c650c91702dc5b0b515c2ac540a70f81ec3d0790f01a0338660ca1902f05c0b615c2b05506c0d0198320600b81682003e0780e01b0340440800f),(recBits% 11 0x343a86d0ba15426845065a6b4968ad0556aa14ba9652aa2143a8650a788f09e02d85a8b41582ac524a394628a3d0798f21e2330658ca1902e05b8b616a2b8568ac1562a8548a714c2943d87a0f01a0338660ca1782e85b0b41642c0570aa0d81a8340640c41802f05a0881082003e0740e01a0240440800f),(recBits% 11 0x343a8650ba1542683d055a4b45682ac556aa95429852ea5544a8850ea19429e43c6784b616b2d4560ab95529251ca30f31e43c0660cb1943205c0b51682b8568ac1562a0538a614a1ec3c0670ca1902e85c0b61682c0570ac1541b0340640c41802f0440840f81e03a0700d0190260480800f),(recBits% 11 0x686d0ca1742283d06a0ab5169ad0558aa55429852ea5144a8850ca14f11e13c05b0b51692d0560ab1552a8524a394628a3d0798f21e0330658c91902e05b8b616a2d0570ad1582a4540a714c1ec3d0780d019c330640bc1702c8580ae1541b0350680cc1883005e0b41102103e0740d81a03204808810)]
theorem table40_0 : correct roots z40.1 d40_0 k40_0 = true := by decide +kernel
theorem single40_0 : fast roots z40.1 z40.2 d40_0 k40_0 1 = true := by decide +kernel
def q40_0 := quick z40.1 z40.2 d40_0 k40_0 2
theorem step40_0_0 : (pairRows.take 40).all q40_0 = true := by decide +kernel
theorem step40_0_1 : ((pairRows.drop 40).take 40).all q40_0 = true := by decide +kernel
theorem step40_0_2 : (((pairRows.drop 40).drop 40).take 40).all q40_0 = true := by decide +kernel
theorem step40_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q40_0 = true := by decide +kernel
theorem double40_0 : fast roots z40.1 z40.2 d40_0 k40_0 2 = true := by
  change pairRows.all q40_0 = true
  apply joinRows 40 step40_0_0
  apply joinRows 40 step40_0_1
  apply joinRows 40 step40_0_2
  exact step40_0_3
theorem checked40_0 : check roots z40.1 z40.2 d40_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table40_0 single40_0 double40_0
theorem pass40 : certify roots z40.1 z40.2 d40_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked40_0,Bool.and_self]
  · decide +kernel
theorem ready40 : ready (base roots) (OddTwo.Small.colour z40.1) z40.2 := word lab tri pass40
def z41 : ℕ × Shade := ((recBits% 11 0x740e80a8502a04c06808c252022242484103205304604c012022630c510a0124244420620c214828850094120228440540a4140250320600b00f), 5)
def d41_0 : Data := ⟨![[(7, 8), (1, 1), (4, 2), (6, 3), (8, 7)], [(3, 8), (7, 0), (5, 4), (8, 2), (0, 7)], [(6, 6), (4, 0), (2, 2), (1, 4), (8, 1)], [(7, 7), (8, 8), (5, 2), (2, 1), (3, 3)]], ![[[144], [96, 144]], [[9], [136], [9, 34]], [[258], [20, 258]], []]⟩
def k41_0 : Cache := ![(recBits% 11 0x686d0ca1542283d06a0ab5169aac556aa954a9852ea594aa89510a1d431e23c2780b616a2d0560ab15529251ca31451e83cc788cc196328648c81702dc5b0b51682b8568ac1542a4540a714a1f03d8790f019c328640bc1742d0590ac1541a8340640c41802e05a0881001e03a0700d81a03204c09011),(recBits% 11 0x343a8650ba1541e835055a8b4d692d0558aad4c29752ca514428750a78cf09e02d85acb51692b055cab15529051ca28f41e63c4660cb1922e05b8b51682b8568aa1502985287c0f61e83c8670cc1943205e0ba1702d85a0b015c2b05506a0d01982f05c0881082003e0780e01a03204808810),(recBits% 11 0x1a1942e84507a0d41569ad25a0ab1552a9550a614ba95528a254428750c790f19e23c25acb51692b055caa94929051c7a0f31e43c0660cb194324640b816e2d4570ac1542a0538a614a1f03d87a0d019c3205e0b81682c8580ae1541b0340660c81883005c0b41101f03c0740d0190260440800f),(recBits% 11 0x1a1d4368650aa1342283d055a8b4968aab554aa54c29652aa254428750c790f19e12d45a4b41582ac550a494828e518a28f41e63c0658c91902e05a8b415c2b4558aa1522985287b0f41e43c0680cc1942f05d0b816c2d0580ae1582a8350680cc1802e05a0800f81e03a06c0d0190260480880f)]
theorem table41_0 : correct roots z41.1 d41_0 k41_0 = true := by decide +kernel
theorem single41_0 : fast roots z41.1 z41.2 d41_0 k41_0 1 = true := by decide +kernel
def q41_0 := quick z41.1 z41.2 d41_0 k41_0 2
theorem step41_0_0 : (pairRows.take 40).all q41_0 = true := by decide +kernel
theorem step41_0_1 : ((pairRows.drop 40).take 40).all q41_0 = true := by decide +kernel
theorem step41_0_2 : (((pairRows.drop 40).drop 40).take 40).all q41_0 = true := by decide +kernel
theorem step41_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q41_0 = true := by decide +kernel
theorem double41_0 : fast roots z41.1 z41.2 d41_0 k41_0 2 = true := by
  change pairRows.all q41_0 = true
  apply joinRows 40 step41_0_0
  apply joinRows 40 step41_0_1
  apply joinRows 40 step41_0_2
  exact step41_0_3
theorem checked41_0 : check roots z41.1 z41.2 d41_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table41_0 single41_0 double41_0
theorem pass41 : certify roots z41.1 z41.2 d41_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked41_0,Bool.and_self]
  · decide +kernel
theorem ready41 : ready (base roots) (OddTwo.Small.colour z41.1) z41.2 := word lab tri pass41
def z42 : ℕ × Shade := ((recBits% 11 0xd408630260440680b0118524248088d0921140a604c01222424808911020e30c510a11242444808910c210288500941242404608a0a81402504806c0b00c), 3)
def d42_0 : Data := ⟨![[(3, 4), (6, 2), (8, 6), (7, 1), (2, 0)], [(7, 7), (8, 8), (1, 0), (3, 1), (5, 4)], [(6, 6), (5, 1), (4, 4), (0, 0), (8, 5)], [(8, 4), (2, 1), (1, 6), (4, 2), (6, 0)]], ![[[132], [72, 132]], [[136], [34, 136]], [[17], [33]], []]⟩
def k42_0 : Cache := ![(recBits% 11 0x68750da1742a84d08a0d4156a2d25a2b41562aa552a554a28950ea14f21e33c4780b616b2d455cab154292520a39451e83cc790f11e0330658c916e2d85a8b415c2b4560aa1522a0538a614a1ec3d0790ce198328640bc1742e05b0b41642c0560aa0d81a8340660c41802f05c0841001f03c0700d81a0260440800f),(recBits% 11 0xd0ea1b42a84d08a0eb5169ad25a2ab15529852ea594aa89510a1d431e33c4784f016c2d45a4ac1572ac554aa14929051ca28f31e43c0650c91902dc5b0b515a2ac550a814e2985287c0f21e0340670cc1943205e0ba16c2c8580ae1582a8360660c81882f05c0b41102103c0700d81a03204c0800f),(recBits% 11 0x1a1b43285d0aa0f41a82ad35a2b41562ab554aa55429852ea594aa8950ea19429e43c6788b616b2d45a4ab9562aa524a39461e83cc780cc1963285c0b716c2d0570ad1582a8538a50f81e43c0680ce1943205e0ba16c2d0590ac0d41a0330640c41782e05a0881082003e0780e81a03204c0880f),(recBits% 11 0x1a1d43685d09a1141e832d45a4b45682ac556aa954aa8530a5d4a28950ea19429e33c4784f016b2d45a4b41572ac550a414728c5147a0f21e23c0660cb1923205c0b716c2d0570ab1542a4540a714c2943d0790f01a0330640bc16c2d0590ac1541b0350660c81883005e0b8168220420780e81c03604c0900f)]
theorem table42_0 : correct roots z42.1 d42_0 k42_0 = true := by decide +kernel
theorem single42_0 : fast roots z42.1 z42.2 d42_0 k42_0 1 = true := by decide +kernel
def q42_0 := quick z42.1 z42.2 d42_0 k42_0 2
theorem step42_0_0 : (pairRows.take 40).all q42_0 = true := by decide +kernel
theorem step42_0_1 : ((pairRows.drop 40).take 40).all q42_0 = true := by decide +kernel
theorem step42_0_2 : (((pairRows.drop 40).drop 40).take 40).all q42_0 = true := by decide +kernel
theorem step42_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q42_0 = true := by decide +kernel
theorem double42_0 : fast roots z42.1 z42.2 d42_0 k42_0 2 = true := by
  change pairRows.all q42_0 = true
  apply joinRows 40 step42_0_0
  apply joinRows 40 step42_0_1
  apply joinRows 40 step42_0_2
  exact step42_0_3
theorem checked42_0 : check roots z42.1 z42.2 d42_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table42_0 single42_0 double42_0
theorem pass42 : certify roots z42.1 z42.2 d42_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked42_0,Bool.and_self]
  · decide +kernel
theorem ready42 : ready (base roots) (OddTwo.Small.colour z42.1) z42.2 := word lab tri pass42
def z43 : ℕ × Shade := ((recBits% 11 0x3a0ea14328630c20540880d0152124044488508a1040a608c092224044c83105208300508a01222284488810c210308520a21242402a0480600b00f), 5)
def d43_0 : Data := ⟨![[(7, 4), (5, 0), (8, 1), (6, 3), (4, 7)], [(7, 1), (4, 8), (3, 0), (8, 2), (1, 6)], [(0, 3), (3, 8), (8, 0), (6, 2), (7, 7)], [(1, 2), (5, 4), (2, 0), (8, 3), (6, 1)]], ![[[48], [48, 132]], [[24], [136], [6, 24]], [[65], [129]], [[6], [36], [6, 40]]]⟩
def k43_0 : Cache := ![(recBits% 11 0x343a86d0ba1542684506a0ab4d692d1558aad552a9530a594aa89510a1d431e43c4780b616a2d25a0ac1562aa550a394628a3cc780cc1943205c0b716c2d0568ac1542a4540a714a1ec3d0790f019c330650c81702d85a0b015c2a83606a0d0198310600b81682204207c0f01d03806c0d0130240440800f),(recBits% 11 0x343285d0aa0f41a82ad45a6b4955aa9530a5d4b295512a1d431e33c4784f016c2d65a4b41582ae558aa14929051ca31451e83cc790cc196324640b816c2d45a0ad1582ac550a915029c530a50f81e0338660c81742e05a0b21602a8350660c81883005c0841001f03a0700d81a0320480880f),(recBits% 11 0xd0ea1b42e85509a1141969ad25a2b4155aaa550a5d4b29550ea18f21e23c2780b616a2d0560ab15428e5187a0f31e43c4780cc1963285c0b616a2d0568ac1562a8548a814e2983e07a0f01a0338660ca1902f05d0b816c2c8580ac0d81a8340640c41802f0440841001f03c0740e01b03404c09011),(recBits% 11 0x1a1d43285d09a0f41a82ad45a6b4968ad0558aad552a9550a614aa94512a2143a863c6788f016b2d45a4b41572aa550a414728c514798f21e0330650c81702dc570ad1582a4540a714a1f03d87a0f21a0338650c81782e05b0b21602b05506c0d41a03005e0b81682103e0740e01902604808810)]
theorem table43_0 : correct roots z43.1 d43_0 k43_0 = true := by decide +kernel
theorem single43_0 : fast roots z43.1 z43.2 d43_0 k43_0 1 = true := by decide +kernel
def q43_0 := quick z43.1 z43.2 d43_0 k43_0 2
theorem step43_0_0 : (pairRows.take 40).all q43_0 = true := by decide +kernel
theorem step43_0_1 : ((pairRows.drop 40).take 40).all q43_0 = true := by decide +kernel
theorem step43_0_2 : (((pairRows.drop 40).drop 40).take 40).all q43_0 = true := by decide +kernel
theorem step43_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q43_0 = true := by decide +kernel
theorem double43_0 : fast roots z43.1 z43.2 d43_0 k43_0 2 = true := by
  change pairRows.all q43_0 = true
  apply joinRows 40 step43_0_0
  apply joinRows 40 step43_0_1
  apply joinRows 40 step43_0_2
  exact step43_0_3
theorem checked43_0 : check roots z43.1 z43.2 d43_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table43_0 single43_0 double43_0
theorem pass43 : certify roots z43.1 z43.2 d43_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked43_0,Bool.and_self]
  · decide +kernel
theorem ready43 : ready (base roots) (OddTwo.Small.colour z43.1) z43.2 := word lab tri pass43
def batch : Palette := [z40, z41, z42, z43]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready40
  · exact ready41
  · exact ready42
  · exact ready43
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B40

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B44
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

def z44 : ℕ × Shade := ((recBits% 11 0xe82d035061943186101d84b0844484d0320430648890906184280488901142204308510818830050096114220290340580a80c), 0)
def d44_0 : Data := ⟨![[(0, 2), (8, 3), (4, 7), (1, 6), (6, 5)], [(8, 5), (7, 7), (2, 2), (3, 3), (6, 1)], [(2, 5), (7, 1), (5, 2), (6, 7), (8, 4)], [(3, 8), (4, 6), (1, 7), (7, 2), (8, 1)]], ![[[17], [17, 34], [17, 72]], [], [], [[10], [18], [10, 20]]]⟩
def k44_0 : Cache := ![(recBits% 11 0xd0ea1942a84d08a0eb5169ad15a0ab155aaa552aa14c29752ca554a28850ea18f19e23c2780b51692d055cab1552a8520a39461e83cc788f019832c650c91902e05b8b61682b0558aa1522a05307b0f21e0340670ca1902f05b0b41642c0360680cc1883005e0b81102003e0780e81b03404c08810),(recBits% 11 0x1a1d4368650ba1342283d065a8b4d692d0558aa95429852ea5144a8850e78cf11e13c05a8b49682ae554aa14828e518a28f41e63c8788f0194324640b816a2d0570ad1582ac548a814e2943e07a0f219c328640bc1742e05b0b41642b8560aa0d8198320620bc1702d0440840f81e03a0700d0190240440800f),(recBits% 11 0x686d0ca1742a84507a0d4156a2d35a4b4155aaa550a614ba96512a21439e43c2780b616a2d25a0ac1562aa51ca31451e63c4780cc1963205c0b716a2b8568ab1522985287c0f61e83c8680ce1982f05d0b816c2d0590b015c2b05506c0d4198320620c01782e05a0841001f03a0700d81a0260480880f),(recBits% 11 0xd0da1742a84507a0cb51692d0558aa954a9852ca5544a8750ca14f21e33c4784b616b2d4560ab9562aa550a494828e518a28f41e63c8780cb1943245c0b716c2d45a0ae15a2ac550a91502985287c0f61e8338660c81782e8590b015c2a8360660c41802f05c0881081f03c0740e01b0320480800f)]
theorem table44_0 : correct roots z44.1 d44_0 k44_0 = true := by decide +kernel
theorem single44_0 : fast roots z44.1 z44.2 d44_0 k44_0 1 = true := by decide +kernel
def q44_0 := quick z44.1 z44.2 d44_0 k44_0 2
theorem step44_0_0 : (pairRows.take 40).all q44_0 = true := by decide +kernel
theorem step44_0_1 : ((pairRows.drop 40).take 40).all q44_0 = true := by decide +kernel
theorem step44_0_2 : (((pairRows.drop 40).drop 40).take 40).all q44_0 = true := by decide +kernel
theorem step44_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q44_0 = true := by decide +kernel
theorem double44_0 : fast roots z44.1 z44.2 d44_0 k44_0 2 = true := by
  change pairRows.all q44_0 = true
  apply joinRows 40 step44_0_0
  apply joinRows 40 step44_0_1
  apply joinRows 40 step44_0_2
  exact step44_0_3
theorem checked44_0 : check roots z44.1 z44.2 d44_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table44_0 single44_0 double44_0
theorem pass44 : certify roots z44.1 z44.2 d44_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked44_0,Bool.and_self]
  · decide +kernel
theorem ready44 : ready (base roots) (OddTwo.Small.colour z44.1) z44.2 := word lab tri pass44
def z45 : ℕ × Shade := ((recBits% 11 0x740d42a810ca18c3080ec2984a43422841021823026009011320c30051889110218428620a4144250490900a4128240340540700c), 0)
def d45_0 : Data := ⟨![[(8, 4), (6, 3), (1, 1), (7, 5), (3, 6)], [(4, 2), (8, 1), (7, 4), (0, 7), (5, 5)], [(7, 7), (5, 4), (8, 3), (2, 1), (3, 5)], [(6, 2), (2, 5), (8, 6), (4, 3), (1, 8)]], ![[[72]], [[48], [129], [48, 65]], [[132], [24, 132], [40, 132]], [[20], [68], [10, 20]]]⟩
def k45_0 : Cache := ![(recBits% 11 0x68750da1742684507a0cb51692d15a0aa954aa8530a594a28950ca14f21e33c4780b59682b055cab154292520a38f41e63c4780cb194324640b816e2d85a8b415c2b4550a814e2985287b0f41e4338660ca1902f05d0b61682c8580ae1582a8350660c81802f05a0881081f03a0700d81a03204c0800f),(recBits% 11 0x343a86d0ca1542683d055a8b4d68aac556aa55429852ea554a28950a788f09e02d85acb51682b055cab1552a8524a31451e63c8658ca1923205b8b616a2d0568ac1562a8538a614a1f03d8790d019c330650bc1702d8590ae1581b0350680cc1882f05c0b41102103e0780e81b0340440800f),(recBits% 11 0x1a1d43685d0aa13422835055a8b4d692d1556aa954a9852aa2543a863c878cf116a2d25a0ac1562aa550a494828e5147a0f21e032c650c81702d85a0ae15a2a8548a814e2943d87a0f01a0330650c81782e85c0b61642c0570ac1541a8340660c81802e05a0881001e03a06c0d0190240440800f),(recBits% 11 0x1a1b42e85508a0d415692d15a0ab155aaa552aa14c296528a254428750ca14f21e33c4784b616b2d45a4ab956292520a39461e83c8788f0196328648c81702dc5b0b41582ac550a91502985287c0f41e43c0680c81702d85a0b215c2b05506a0d01983105e0b8168210400780e81c0360480880f)]
theorem table45_0 : correct roots z45.1 d45_0 k45_0 = true := by decide +kernel
theorem single45_0 : fast roots z45.1 z45.2 d45_0 k45_0 1 = true := by decide +kernel
def q45_0 := quick z45.1 z45.2 d45_0 k45_0 2
theorem step45_0_0 : (pairRows.take 40).all q45_0 = true := by decide +kernel
theorem step45_0_1 : ((pairRows.drop 40).take 40).all q45_0 = true := by decide +kernel
theorem step45_0_2 : (((pairRows.drop 40).drop 40).take 40).all q45_0 = true := by decide +kernel
theorem step45_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q45_0 = true := by decide +kernel
theorem double45_0 : fast roots z45.1 z45.2 d45_0 k45_0 2 = true := by
  change pairRows.all q45_0 = true
  apply joinRows 40 step45_0_0
  apply joinRows 40 step45_0_1
  apply joinRows 40 step45_0_2
  exact step45_0_3
theorem checked45_0 : check roots z45.1 z45.2 d45_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table45_0 single45_0 double45_0
theorem pass45 : certify roots z45.1 z45.2 d45_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked45_0,Bool.and_self]
  · decide +kernel
theorem ready45 : ready (base roots) (OddTwo.Small.colour z45.1) z45.2 := word lab tri pass45
def z46 : ℕ × Shade := ((recBits% 11 0x1d05a06a1541a810c204c05808c25842434428490320430648890112222414610c0142280450891102102884a092118150270360580a814), 2)
def d46_0 : Data := ⟨![[(8, 0), (4, 3), (2, 5), (1, 1), (3, 7)], [(6, 1), (0, 6), (5, 4), (7, 0), (8, 5)], [(4, 1), (6, 4), (8, 8), (2, 3), (7, 7)], [(8, 4), (1, 5), (3, 6), (6, 0), (7, 1)]], ![[[24], [6, 24]], [[33], [129], [96, 129]], [[132], [144], [68, 144]], [[10], [72], [72, 132]]]⟩
def k46_0 : Cache := ![(recBits% 11 0x343a8650ba1342283ad45a6b49682ab554aa55429852ea554a289510a19429e43c6788f09e02d65a4b41582ae554aa14929051ca31451e83cc780cb1943205c0b716a2b0558aa15229c530a50f61e8340670c81782e05a0b21602b8550680cc1903005e0b81682203e0780e01a03204c08810),(recBits% 11 0x1a1b43285d0aa1141e82ad45a4b45682ac554aa55429852aa5143a853c878cf096b2d45a4ac1572ac524a41471e63c4780cc196324640b816a2d0570ad1562a8548a80f81e83c8780d019c330650c81782e85c0b41642c05506c0d4198320620c01782d0440841001f03c0740e01b03204c0880f),(recBits% 11 0x68750da1742a84d06a0ab4d68aab554aa554296528a2143a8650a790f19e02d85acb51682b0558aa14929051ca28f41e63c8788cc194324640b816c2d45a0ad1582ac550a915029c5307c0f61e83c8680cc1942f05d0b816c2c8580ae0d81a8340640c41802e05a0880f81e0360680c8130240440800f),(recBits% 11 0x68750da1942684507a0cb4d692d15a0aad54aa852ea594aa8850ea14f21e23c2780b61682b0554aa14928e518a28f41e63c8780cc196324640b816c2d45a0ae15a2b0550a814e2985287c0f21e0340670cc1943205e0ba1682c8580ae1581b0350620c01702d0440841001e03a0700d81a03204c0880f)]
theorem table46_0 : correct roots z46.1 d46_0 k46_0 = true := by decide +kernel
theorem single46_0 : fast roots z46.1 z46.2 d46_0 k46_0 1 = true := by decide +kernel
def q46_0 := quick z46.1 z46.2 d46_0 k46_0 2
theorem step46_0_0 : (pairRows.take 40).all q46_0 = true := by decide +kernel
theorem step46_0_1 : ((pairRows.drop 40).take 40).all q46_0 = true := by decide +kernel
theorem step46_0_2 : (((pairRows.drop 40).drop 40).take 40).all q46_0 = true := by decide +kernel
theorem step46_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q46_0 = true := by decide +kernel
theorem double46_0 : fast roots z46.1 z46.2 d46_0 k46_0 2 = true := by
  change pairRows.all q46_0 = true
  apply joinRows 40 step46_0_0
  apply joinRows 40 step46_0_1
  apply joinRows 40 step46_0_2
  exact step46_0_3
theorem checked46_0 : check roots z46.1 z46.2 d46_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table46_0 single46_0 double46_0
theorem pass46 : certify roots z46.1 z46.2 d46_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked46_0,Bool.and_self]
  · decide +kernel
theorem ready46 : ready (base roots) (OddTwo.Small.colour z46.1) z46.2 := word lab tri pass46
def z47 : ℕ × Shade := ((recBits% 11 0x1d05a06a154086101a02c046149052022244084cc192224248083105184304600a112224044086108148248470560980d0190300540680c), 0)
def d47_0 : Data := ⟨![[(8, 4), (7, 7), (3, 6), (4, 1), (6, 2)], [(5, 4), (8, 8), (3, 3), (4, 6), (7, 1)], [(1, 5), (2, 6), (8, 3), (7, 2), (6, 1)], [(0, 1), (6, 3), (2, 5), (8, 2), (1, 6)]], ![[[72], [20, 72]], [[144], [96, 144]], [], [[3], [5], [65]]]⟩
def k47_0 : Cache := ![(recBits% 11 0x343a86d0ca17426845075a8b49682ac556aa14c29752ca5144a8850ea14f19e23c2780b59682ae558aa954290518a28f41e43c0658c91902e05b8b616a2d0570ac1562a8548a814e2985287c0f21e0340660ca1702d85a0b215c2b05506c0d4198320620c0170220420800f01c0360680c8130240440800f),(recBits% 11 0xd0ea1b43285509a1141e82ad15a0aad54aa852ea594a28850ea19429e43c6788b616b2d25a0ac1572ac554aa14928e518a28f41e43c4660cb1922e05b8b515a2b0558a915029c5307c0f21e0340660ca1782e05b0b41642b85506c0d4190310600b81102104007c0f01d03806c0d0190260480800f),(recBits% 11 0x1a1d43685d09a1141a82ad45a2b41562aa552a614b294512a1d432853c6788f09e02d65a8b49682ae558aa14828e5147a0f31e43c4780cc194324640b816e2d0568ac1562a4540a714c1f03d87a0f21e0340670cc1902f05c0b61642c0570ac1541b0350680cc1883005e0b8168220420800e81b03204c09010),(recBits% 11 0x1a1942e85509a0f4196a2d35a4b41562ab552aa14c29752aa5144a8850ea18f21e33c4780b616b2d45a0ac1572a8520a38f41e63c8788f0198328648c81702dc5a0ad1582ac548a814c1f03d87a0f21e0340670ca1902e05b0b41642c0570ac0d41a0330640c41802f05c0840f81e03a06809011)]
theorem table47_0 : correct roots z47.1 d47_0 k47_0 = true := by decide +kernel
theorem single47_0 : fast roots z47.1 z47.2 d47_0 k47_0 1 = true := by decide +kernel
def q47_0 := quick z47.1 z47.2 d47_0 k47_0 2
theorem step47_0_0 : (pairRows.take 40).all q47_0 = true := by decide +kernel
theorem step47_0_1 : ((pairRows.drop 40).take 40).all q47_0 = true := by decide +kernel
theorem step47_0_2 : (((pairRows.drop 40).drop 40).take 40).all q47_0 = true := by decide +kernel
theorem step47_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q47_0 = true := by decide +kernel
theorem double47_0 : fast roots z47.1 z47.2 d47_0 k47_0 2 = true := by
  change pairRows.all q47_0 = true
  apply joinRows 40 step47_0_0
  apply joinRows 40 step47_0_1
  apply joinRows 40 step47_0_2
  exact step47_0_3
theorem checked47_0 : check roots z47.1 z47.2 d47_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table47_0 single47_0 double47_0
theorem pass47 : certify roots z47.1 z47.2 d47_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked47_0,Bool.and_self]
  · decide +kernel
theorem ready47 : ready (base roots) (OddTwo.Small.colour z47.1) z47.2 := word lab tri pass47
def batch : Palette := [z44, z45, z46, z47]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready44
  · exact ready45
  · exact ready46
  · exact ready47
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B44
