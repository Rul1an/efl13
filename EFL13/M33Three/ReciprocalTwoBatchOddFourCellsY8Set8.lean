module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B128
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

def z128 : ℕ × Shade := ((recBits% 11 0x1d055021943181502184b084849011020640a810c09122224408310414428048890116218428610a6128248450880a81482804e0680a00d), 0)
def d128_0 : Data := ⟨![[(6, 6), (8, 2), (5, 7), (7, 8), (3, 4)], [(4, 7), (6, 4), (8, 3), (7, 2), (1, 1)], [(5, 1), (8, 7), (6, 8), (4, 4), (2, 2)], [(3, 3), (2, 5), (7, 6), (0, 4), (8, 8)]], ![[[96], [9, 96], [96, 136]], [], [[20], [68], [96]], [[9], [9, 144]]]⟩
def k128_0 : Cache := ![(recBits% 11 0x68750da1942a84d08a0f4156a2d25a2b41552a9550a614b295528a25432853c878cb596a2d2560ab955292520a39461e83cc788f0196324640b816e2d45a0ae1562a8548a814c1ec3d0780d0198328640bc1742e05b0b21602b8560aa0d41983205e0b81682104007c0f01d03806c0d0190260480880f),(recBits% 11 0x343685d0aa13422835055a8b4968aaa552aa14c29652aa5144a8750c790f11e02d85acb51682b055cab14929051ca28f41e63c8788cc196328648c81702dc5a8b415a2b0558aa1522a0538a614a1f03d0790d019c330650ba1702d8590b01581a8340660c41802f05c0b41082003c0700d81a0320440800f),(recBits% 11 0x1a1d4368650aa1342283d055a8b4968ad0558aad552a952ea594aa94512a2143a853c6784b616b2d25a0ab954292520a31451e83c8788cc196328648b716c2d4570ad1562a4540a714c1e83c8780ca1902f05c0b61682c8570ac1541b0350680c81883005c0b41001f03c0700d81a0240440800f),(recBits% 11 0x686d0ca1541e835055a8b4d682ac556aa54c297528a25432853c878cf11e13c05b0b596a2d2560ab9562a8524a39451e83cc790f11e0330658ca1702dc5b0ad1582ac550a914c2943e07b0f41e4338660c81782e85b0b41642b85606c0d41a03305e0b81102003c0740d8190260440800f)]
theorem table128_0 : correct roots z128.1 d128_0 k128_0 = true := by decide +kernel
theorem single128_0 : fast roots z128.1 z128.2 d128_0 k128_0 1 = true := by decide +kernel
def q128_0 := quick z128.1 z128.2 d128_0 k128_0 2
theorem step128_0_0 : (pairRows.take 40).all q128_0 = true := by decide +kernel
theorem step128_0_1 : ((pairRows.drop 40).take 40).all q128_0 = true := by decide +kernel
theorem step128_0_2 : (((pairRows.drop 40).drop 40).take 40).all q128_0 = true := by decide +kernel
theorem step128_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q128_0 = true := by decide +kernel
theorem double128_0 : fast roots z128.1 z128.2 d128_0 k128_0 2 = true := by
  change pairRows.all q128_0 = true
  apply joinRows 40 step128_0_0
  apply joinRows 40 step128_0_1
  apply joinRows 40 step128_0_2
  exact step128_0_3
theorem checked128_0 : check roots z128.1 z128.2 d128_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table128_0 single128_0 double128_0
theorem pass128 : certify roots z128.1 z128.2 d128_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked128_0,Bool.and_self]
  · decide +kernel
theorem ready128 : ready (base roots) (OddTwo.Small.colour z128.1) z128.2 := word lab tri pass128
def z129 : ℕ × Shade := ((recBits% 11 0x3a0ea1541a810c20540980a90911220422815021823004848911120c304510a11242444808a0c2180290500901182282b04c0941201903005c0700c), 2)
def d129_0 : Data := ⟨![[(7, 6), (2, 0), (5, 1), (6, 8), (8, 4)], [(2, 4), (8, 3), (7, 1), (3, 0), (4, 8)], [(5, 3), (1, 7), (8, 0), (3, 4), (6, 1)], [(6, 3), (4, 0), (7, 7), (8, 5), (0, 1)]], ![[[68], [34, 68]], [[24], [144]], [[34]], [[129], [20, 129]]]⟩
def k129_0 : Cache := ![(recBits% 11 0x34368650ba1141e835055a6b4968aac556aa954a9852ea5944a8850ea18f21e13c05b0b51692d0560ab14728c5147a0f31e23c0660cb1922e05b8b415a2ac550a91502943e07b0f41e43c0680ce1983205e0ba16c2d0590b015c2b0360680cc190310600bc1702d0440841001e03a06c0c8130240440800f),(recBits% 11 0x68750da1942a84d08a0f41569ad1558aa55429852ea5544a8850a790f19e23c2780b616a2d25a0ac1572ac554a494828e518798f21e23c0660ca1923205c0b716c2d4570ad1582ac548a714c2943d0780ce1983285d0b61682c0570ac1541a0330640c41782e05a0881082003806c0d0130240440800f),(recBits% 11 0x68750da1542684506a0ab51692d15a0ab1552a9550a614ba9652aa5144a8850ea18f19e23c25a8b49682ae558aa95428e518a28f41e63c8788cc1943245c0b716c2b8560a91502983e07a0f21a0338660ca1902e85c0b41642c0570ac1541b0340640c41782d0440841001d03806c0d0190260480880f),(recBits% 11 0xd0ea1942e85507a0d4156a2d35a0ab154aa8530a5d4aa94510a18f21e23c25b0b596a2d2560ab9562aa520a39461e83cc790f019832c650c91902e05b8b51682b8568ac1562a8540a714a1f03d87a0d01983205d0b81682c0570aa0d81a8340660c81802e05a0881082003e0700d81a0320440800f)]
theorem table129_0 : correct roots z129.1 d129_0 k129_0 = true := by decide +kernel
theorem single129_0 : fast roots z129.1 z129.2 d129_0 k129_0 1 = true := by decide +kernel
def q129_0 := quick z129.1 z129.2 d129_0 k129_0 2
theorem step129_0_0 : (pairRows.take 40).all q129_0 = true := by decide +kernel
theorem step129_0_1 : ((pairRows.drop 40).take 40).all q129_0 = true := by decide +kernel
theorem step129_0_2 : (((pairRows.drop 40).drop 40).take 40).all q129_0 = true := by decide +kernel
theorem step129_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q129_0 = true := by decide +kernel
theorem double129_0 : fast roots z129.1 z129.2 d129_0 k129_0 2 = true := by
  change pairRows.all q129_0 = true
  apply joinRows 40 step129_0_0
  apply joinRows 40 step129_0_1
  apply joinRows 40 step129_0_2
  exact step129_0_3
theorem checked129_0 : check roots z129.1 z129.2 d129_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table129_0 single129_0 double129_0
theorem pass129 : certify roots z129.1 z129.2 d129_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked129_0,Bool.and_self]
  · decide +kernel
theorem ready129 : ready (base roots) (OddTwo.Small.colour z129.1) z129.2 := word lab tri pass129
def z130 : ℕ × Shade := ((recBits% 11 0x6a0d408670260340461090d10a204248450820530460091121240444608a21422484588610a2103104a092120230450540a01201a0320540a00e), 2)
def d130_0 : Data := ⟨![[(8, 7), (0, 8), (4, 1), (1, 3), (6, 4)], [(2, 1), (7, 5), (3, 0), (8, 4), (6, 6)], [(7, 4), (6, 8), (2, 5), (5, 1), (8, 6)], [(4, 5), (7, 6), (8, 1), (5, 3), (1, 0)]], ![[[3], [18], [18, 65]], [], [[36], [96]], []]⟩
def k130_0 : Cache := ![(recBits% 11 0x68750ca17426845075a8b4d682ac554aa55429852ea594aa89510a1d429e33c4784f016b2d45a4ab9562aa550a414728a3d0798f11e0330658ca1923205b8b616a2d0570ac1542a4540a70f61e43c0680ce1943205e0b61642c05506c0d0198320620c01682204007c0f01d0360640880f),(recBits% 11 0x68750ca1742a84d07a0ab5169ad25a0ab155aa8530a5d4b289510a1d429e33c4780b59692d055cab155290518a28f41e63c8788f0196324640b816c2d4570ad1582ac550a915029c530a50f81e43c0680ce1942f05d0b816c2d0580ae1582a83606a0c81883005c0841001f03a0700d81a0260440800f),(recBits% 11 0x686d0ca1742a84506a0ab5169ad2558aad552a9530a5d4aa89510a1d431e43c05b0b596a2d0560ab954292520a39451e83c8788f0194324640b816a2b8560aa15229c530a50f81ec3d0790d019c328640bc1742e05b0b41602b8560aa0d81a8330640c41782e05a0840f81e03a0700d01902604808810),(recBits% 11 0xd0da1742a84d08a0cb5169ad2558aa95429852ea594a289510a1d429e43c4784b616b2d45a4b41582ae558aa95429051ca31451e83c8788cc1943205c0b616a2d0560ab1542a4538a614a1f03d87a0f219c330650ba1702d8590b015c1a8340660c41802e05a0841001e03a06c0d0190240440800f)]
theorem table130_0 : correct roots z130.1 d130_0 k130_0 = true := by decide +kernel
theorem single130_0 : fast roots z130.1 z130.2 d130_0 k130_0 1 = true := by decide +kernel
def q130_0 := quick z130.1 z130.2 d130_0 k130_0 2
theorem step130_0_0 : (pairRows.take 40).all q130_0 = true := by decide +kernel
theorem step130_0_1 : ((pairRows.drop 40).take 40).all q130_0 = true := by decide +kernel
theorem step130_0_2 : (((pairRows.drop 40).drop 40).take 40).all q130_0 = true := by decide +kernel
theorem step130_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q130_0 = true := by decide +kernel
theorem double130_0 : fast roots z130.1 z130.2 d130_0 k130_0 2 = true := by
  change pairRows.all q130_0 = true
  apply joinRows 40 step130_0_0
  apply joinRows 40 step130_0_1
  apply joinRows 40 step130_0_2
  exact step130_0_3
theorem checked130_0 : check roots z130.1 z130.2 d130_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table130_0 single130_0 double130_0
theorem pass130 : certify roots z130.1 z130.2 d130_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked130_0,Bool.and_self]
  · decide +kernel
theorem ready130 : ready (base roots) (OddTwo.Small.colour z130.1) z130.2 := word lab tri pass130
def z131 : ℕ × Shade := ((recBits% 11 0x741681d0150a19c0981101121241444841029832404488890620a410600a21422444508810a210310600a2140248470540a41401a02c0500700d), 1)
def d131_0 : Data := ⟨![[(3, 3), (6, 5), (4, 0), (5, 4), (8, 6)], [(8, 2), (6, 3), (2, 0), (1, 8), (7, 5)], [(8, 0), (6, 2), (7, 8), (0, 4), (2, 7)], [(5, 0), (4, 7), (8, 5), (3, 2), (7, 3)]], ![[[24], [40]], [[258], [5, 258]], [[65], [129]], [[24], [24, 33]]]⟩
def k131_0 : Cache := ![(recBits% 11 0x34368650ba1141e835055a6b45682ac554aa54c29752ca554a289510a1d432853c8788f016c2d65a8ab9562a8524a414728a3d0788f01943245c0b616a2d0570ac1542a4538a60f81ec340670ca1782e85b0b41642c0560aa0d81a8340660c41802e0440800f81e03a0700d8190240440800f),(recBits% 11 0x68750ca1342283d065a6b4968ad0556aa954aa852ea554a28850ea18f21e23c05b0b596a2d0560ab954292520a39451e83cc790f11e0330658ca1923205c0b716a2b0558aa1522a0538a50f61e83c8780d019c3205e0b816c2c8570ac1541b0340660c81883005c0b41101f03c0700d0190260440800f),(recBits% 11 0x68750da1942e84d07a0cb5169ad15a0ab154aa852ea554a28950a790f19e02d85acb51682ae558aa14728a3d0798f21e23c0660cb194324640b716c2d0570ad1582ac550a914e2985287c0f61e83c8780ce198328640bc1742e05a0b21582a8350680cc1903105e0b81001f03c06c0d0190260440800f),(recBits% 11 0x1a1b42e85509a1141a82ad35a4b41552a9550a5d4b295528a1d432853c878cf11e12d85a8b49682b055cab1552a8524a414728a3d0798f2198328648b816c2d4570ad1562a0538a60f81e0338660c81782e05a0b21602b85506c0d01903105e0b81102104007c0f01d0380680c8130240440800f)]
theorem table131_0 : correct roots z131.1 d131_0 k131_0 = true := by decide +kernel
theorem single131_0 : fast roots z131.1 z131.2 d131_0 k131_0 1 = true := by decide +kernel
def q131_0 := quick z131.1 z131.2 d131_0 k131_0 2
theorem step131_0_0 : (pairRows.take 40).all q131_0 = true := by decide +kernel
theorem step131_0_1 : ((pairRows.drop 40).take 40).all q131_0 = true := by decide +kernel
theorem step131_0_2 : (((pairRows.drop 40).drop 40).take 40).all q131_0 = true := by decide +kernel
theorem step131_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q131_0 = true := by decide +kernel
theorem double131_0 : fast roots z131.1 z131.2 d131_0 k131_0 2 = true := by
  change pairRows.all q131_0 = true
  apply joinRows 40 step131_0_0
  apply joinRows 40 step131_0_1
  apply joinRows 40 step131_0_2
  exact step131_0_3
theorem checked131_0 : check roots z131.1 z131.2 d131_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table131_0 single131_0 double131_0
theorem pass131 : certify roots z131.1 z131.2 d131_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked131_0,Bool.and_self]
  · decide +kernel
theorem ready131 : ready (base roots) (OddTwo.Small.colour z131.1) z131.2 := word lab tri pass131
def batch : Palette := [z128, z129, z130, z131]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready128
  · exact ready129
  · exact ready130
  · exact ready131
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B128

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B132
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

def z132 : ℕ × Shade := ((recBits% 11 0x1d01506194318130220330a612c212124044484d029813004889011220c414610c1122228430840c21802584608a110140270340600a814), 3)
def d132_0 : Data := ⟨![[(3, 7), (6, 1), (1, 6), (8, 0), (4, 4)], [(3, 2), (8, 8), (2, 1), (5, 7), (7, 6)], [(7, 0), (8, 7), (0, 1), (6, 8), (1, 2)], [(4, 1), (2, 7), (6, 0), (8, 5), (5, 8)]], ![[[10], [10, 20], [10, 257]], [[36], [132], [40, 132]], [[3], [129]], [[20], [20, 33]]]⟩
def k132_0 : Cache := ![(recBits% 11 0xd0ea1742a83d06a0ab4d692d15a0aad552a9530a5d4b295528a254428750ca14f21e33c4780b616b2d455cab154292520a28f31e23c0660ca1922e05b8b616a2d0568ab1542a4540a714c2943d87a0f2198328640ba16c2d0580ae1581b0350620c01782e0440840f81e03a0700d81a03204c0800f),(recBits% 11 0x343a86d0ca1542684507a0ab4d692d15a0aad552a952ea514428750c790f11e13c05b0b596a2d2560ab9552a8520a394628a3c8788f0198328648b816a2b8560ab1542a4538a614a1f03d87a0f21a0338650c81782e85c0b41642b8560aa0d81a8330620c01782204207c0f01d0380680c8130240440800f),(recBits% 11 0x686d0ca15426845055a8b4d692d1558aad552a9530a594aa8850c790f11e13c05b0b51692d0560ab1552a8524a31451e83cc790f11e0330658ca1922dc5b0b51682b4560ab1542a4540a614a1f03d87a0f21e0340670cc1942e05b0b41642c05506a0cc1903105c0b41082003e0780e81c03406409010),(recBits% 11 0x1a1d43285d0aa1341e835055a8b4968aac556aa954aa852ea594a289510a1d432853c6784f016c2d25a0ac1572a8524a414628a3cc790f1196324640b716c2d0568ac1562a8538a614a1f03d87a0f21a03385d0b816c2c8580ae0d81a8340660c01782e05a0881001e03a0700d8190260480800f)]
theorem table132_0 : correct roots z132.1 d132_0 k132_0 = true := by decide +kernel
theorem single132_0 : fast roots z132.1 z132.2 d132_0 k132_0 1 = true := by decide +kernel
def q132_0 := quick z132.1 z132.2 d132_0 k132_0 2
theorem step132_0_0 : (pairRows.take 40).all q132_0 = true := by decide +kernel
theorem step132_0_1 : ((pairRows.drop 40).take 40).all q132_0 = true := by decide +kernel
theorem step132_0_2 : (((pairRows.drop 40).drop 40).take 40).all q132_0 = true := by decide +kernel
theorem step132_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q132_0 = true := by decide +kernel
theorem double132_0 : fast roots z132.1 z132.2 d132_0 k132_0 2 = true := by
  change pairRows.all q132_0 = true
  apply joinRows 40 step132_0_0
  apply joinRows 40 step132_0_1
  apply joinRows 40 step132_0_2
  exact step132_0_3
theorem checked132_0 : check roots z132.1 z132.2 d132_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table132_0 single132_0 double132_0
theorem pass132 : certify roots z132.1 z132.2 d132_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked132_0,Bool.and_self]
  · decide +kernel
theorem ready132 : ready (base roots) (OddTwo.Small.colour z132.1) z132.2 := word lab tri pass132
def z133 : ℕ × Shade := ((recBits% 11 0xe82d01506a040b808c2521221440841039822444848990620a410618a012424448085108188308600a414424045054098120190300580700d), 3)
def d133_0 : Data := ⟨![[(2, 5), (4, 0), (5, 6), (8, 2), (3, 8)], [(6, 0), (4, 5), (8, 6), (1, 7), (3, 2)], [(8, 4), (2, 2), (0, 0), (7, 7), (6, 5)], [(6, 1), (1, 5), (7, 6), (5, 2), (8, 7)]], ![[[20], [48], [20, 258]], [[24], [72], [18, 72]], [[5], [65]], []]⟩
def k133_0 : Cache := ![(recBits% 11 0x1a1942e85509a0f41a82ad45a6b49682ab554aa55429852ea594aa8850ea19429e43c6784f016b2d25a0ab9562aa524a414728c514798f0196324640b816e2d4570ad1542a4540a614a1ec3d0780d019c2f05d0b81682c8570aa0d41a0330640c01782e0440841001f03a0700d81a0260480800f),(recBits% 11 0x343a85d0aa13422835055a8b4d692d0556aa954aa8530a5d4b295528a254428750ca14f21e33c4784b59692b055cab15529251ca30f41e63c8780cb194324640b816c2d45a0ae1582ac548a814e2985287a0f01a0338640bc1702d0580ae1541a0330640c01782d0440800f81e03a0700d81a03204c0800f),(recBits% 11 0x68750da1942e84d08a0cb51692d1558aa954aa8530a594a28950ca14f19e23c25acb51692d055cab15428c5147a0f31e43c4780cc196328648c81702d85a0ae15a2ac550a91502985287c0f41e43c0680ce1983205e0ba1702d85a0b21602a83606a0d01983005c0b4110210400780e81c0260480800f),(recBits% 11 0x686d0ca1542283d065a8b4d68ad0558aad54aa8530a5d4aa89510a19429e43c4784b616b2d2560ab9562aa520a39461e83c8788f0198328648b616a2d0570ac1542a4538a614a1ec3d0790f01a0338650c81782e85c0b215c2b05506c0d41a0320620c01782d0440841001e03a0700d81a03204c0900f)]
theorem table133_0 : correct roots z133.1 d133_0 k133_0 = true := by decide +kernel
theorem single133_0 : fast roots z133.1 z133.2 d133_0 k133_0 1 = true := by decide +kernel
def q133_0 := quick z133.1 z133.2 d133_0 k133_0 2
theorem step133_0_0 : (pairRows.take 40).all q133_0 = true := by decide +kernel
theorem step133_0_1 : ((pairRows.drop 40).take 40).all q133_0 = true := by decide +kernel
theorem step133_0_2 : (((pairRows.drop 40).drop 40).take 40).all q133_0 = true := by decide +kernel
theorem step133_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q133_0 = true := by decide +kernel
theorem double133_0 : fast roots z133.1 z133.2 d133_0 k133_0 2 = true := by
  change pairRows.all q133_0 = true
  apply joinRows 40 step133_0_0
  apply joinRows 40 step133_0_1
  apply joinRows 40 step133_0_2
  exact step133_0_3
theorem checked133_0 : check roots z133.1 z133.2 d133_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table133_0 single133_0 double133_0
theorem pass133 : certify roots z133.1 z133.2 d133_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked133_0,Bool.and_self]
  · decide +kernel
theorem ready133 : ready (base roots) (OddTwo.Small.colour z133.1) z133.2 := word lab tri pass133
def z134 : ℕ × Shade := ((recBits% 11 0x3a0ea143286102602c04614c2584241440845081802424808310414428450091114218428620c21402484808e0940d01902c0540a00c), 0)
def d134_0 : Data := ⟨![[(4, 5), (8, 6), (5, 3), (7, 4), (3, 8)], [(2, 4), (5, 5), (4, 7), (6, 8), (7, 6)], [(1, 8), (7, 5), (0, 4), (8, 7), (6, 6)], [(8, 1), (2, 8), (1, 5), (3, 4), (6, 2)]], ![[[24], [24, 34], [24, 132]], [], [[65], [65, 258]], [[258]]]⟩
def k134_0 : Cache := ![(recBits% 11 0x68750da1942a84d08a0ab51692d1554aa55429852aa5144a8750ca14f21e33c2780b59692d0560ab9562aa550a494828e5187a0f31e232c648c81702dc5a8b415c2ac550a91502943d87a0d019c330650bc1742d8580ae1581a8340660c81802f05c0b4110210400780e81c0360680c8130240440800f),(recBits% 11 0x68750da1942e85509a1141e835055a6b45682ab554aa55429752ca554428750ca14f21e23c05b0b51692d0560ab15529251ca28f41e63c0660cb1902e05b8b615c2b4560a814e2943d8790f01a0338650bc1742d85a0b21582a83606a0d0198320620c01782e05a0841001f03a0700d0130240440800f),(recBits% 11 0x1a1d43285d09a0d4156a2d35a4b41562ab554aa14c29752ca5144a8850a78cf11e13c05acb51692d055cab1552a8520a28f41e63c8788f0198328648c81702dc5b0b51682b8568ab1502985287b0f41e43c0680ce198328640bc1742e05b0b21602b03606a0d0198310600b81682104007c0e81a03204c09010),(recBits% 11 0xd0da1742684507a0cb4d692d15a0ab1552a9530a5d4b294512a2143a8650a78cf11e12d45a4b41572ac550a414628a3d0798f21e23c0660ca1923205b8b61682b8558aa1522a0538a614a1f03d0790f01a0338660bc1742d85a0b21602b85506c0cc1902f05c0b41102103c0740e01b03204c09010)]
theorem table134_0 : correct roots z134.1 d134_0 k134_0 = true := by decide +kernel
theorem single134_0 : fast roots z134.1 z134.2 d134_0 k134_0 1 = true := by decide +kernel
def q134_0 := quick z134.1 z134.2 d134_0 k134_0 2
theorem step134_0_0 : (pairRows.take 40).all q134_0 = true := by decide +kernel
theorem step134_0_1 : ((pairRows.drop 40).take 40).all q134_0 = true := by decide +kernel
theorem step134_0_2 : (((pairRows.drop 40).drop 40).take 40).all q134_0 = true := by decide +kernel
theorem step134_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q134_0 = true := by decide +kernel
theorem double134_0 : fast roots z134.1 z134.2 d134_0 k134_0 2 = true := by
  change pairRows.all q134_0 = true
  apply joinRows 40 step134_0_0
  apply joinRows 40 step134_0_1
  apply joinRows 40 step134_0_2
  exact step134_0_3
theorem checked134_0 : check roots z134.1 z134.2 d134_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table134_0 single134_0 double134_0
theorem pass134 : certify roots z134.1 z134.2 d134_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked134_0,Bool.and_self]
  · decide +kernel
theorem ready134 : ready (base roots) (OddTwo.Small.colour z134.1) z134.2 := word lab tri pass134
def z135 : ℕ × Shade := ((recBits% 11 0x3a02a1541a810c61840a81101984a2244284908a1040a810c1180244418828c2182248458850c6144250440540a4140260480680c817), 0)
def d135_0 : Data := ⟨![[(7, 8), (4, 5), (5, 7), (6, 3), (1, 1)], [(7, 5), (8, 2), (0, 7), (4, 3), (6, 1)], [(1, 3), (7, 4), (2, 5), (8, 8), (3, 1)], [(2, 1), (5, 3), (3, 2), (8, 6), (6, 8)]], ![[[34], [96]], [[17], [129], [17, 258]], [[258], [72, 258], [136, 258]], []]⟩
def k135_0 : Cache := ![(recBits% 11 0x1a1b43285509a1141e835055a8b4d692ac556aa954a9852ea5544a8750c790f016c2d45a4b41582ac554aa14928e518a28f41e63c0660cb1923205c0b716a2d0568ab1522a0530a50f81ec3d0680ce1983205d0b81682c0570aa0d4198320620c01782d0420800f81e03a0700d81a0240440800f),(recBits% 11 0x343a86d0ca1342282ad45a4b45562ab554aa54c29752aa25431e33c4784b596a2d25a0ab9562aa550a414628a3d0790f11e0330658ca1923205c0b716c2d45a0ae15a2b0558aa1522a05287c0f41e43c0680cc1902f05c0b61682b05506c0d4198320620c0170220420800f81e03a0700d0190260480800f),(recBits% 11 0x1a1d42e84d07a0ab5169ad25a0aad552a8530a5d4a289510a1cf21e33c2780b596a2d0560ab9552a8524a414728c5147a0f31e43c4780cb194324640b816e2d0570ac1562a4540a714c2943d0790f01a0338650c81782e85c0b015c2b05506a0d01983005c0b41102103e0740d01902604808810),(recBits% 11 0xd0ea1942e85509a0f41a82ad45a6b4968ad0558aa55429852ea594aa89510a1d429e33c4780b59692d055cab15528e518a28f41e43c0660cb1902e05b8b615a2b0550a91502943d8790f01a0338650bc1742e05b0b41642c0570ac0d81a8330640c41802e05a0881001f03806c0d0130240440800f)]
theorem table135_0 : correct roots z135.1 d135_0 k135_0 = true := by decide +kernel
theorem single135_0 : fast roots z135.1 z135.2 d135_0 k135_0 1 = true := by decide +kernel
def q135_0 := quick z135.1 z135.2 d135_0 k135_0 2
theorem step135_0_0 : (pairRows.take 40).all q135_0 = true := by decide +kernel
theorem step135_0_1 : ((pairRows.drop 40).take 40).all q135_0 = true := by decide +kernel
theorem step135_0_2 : (((pairRows.drop 40).drop 40).take 40).all q135_0 = true := by decide +kernel
theorem step135_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q135_0 = true := by decide +kernel
theorem double135_0 : fast roots z135.1 z135.2 d135_0 k135_0 2 = true := by
  change pairRows.all q135_0 = true
  apply joinRows 40 step135_0_0
  apply joinRows 40 step135_0_1
  apply joinRows 40 step135_0_2
  exact step135_0_3
theorem checked135_0 : check roots z135.1 z135.2 d135_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table135_0 single135_0 double135_0
theorem pass135 : certify roots z135.1 z135.2 d135_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked135_0,Bool.and_self]
  · decide +kernel
theorem ready135 : ready (base roots) (OddTwo.Small.colour z135.1) z135.2 := word lab tri pass135
def batch : Palette := [z132, z133, z134, z135]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready132
  · exact ready133
  · exact ready134
  · exact ready135
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B132

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B136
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

def z136 : ℕ × Shade := ((recBits% 11 0x3a0b40541a810ca0540981101d8424248288d08a1040c608c09802444808911120a3044988a112214420620c2180258440520981281a0300580a814), 6)
def d136_0 : Data := ⟨![[(7, 7), (8, 0), (3, 1), (4, 4), (2, 2)], [(6, 4), (7, 0), (5, 1), (8, 2), (1, 3)], [(8, 1), (4, 5), (5, 4), (6, 0), (7, 2)], [(0, 5), (3, 3), (2, 1), (1, 4), (6, 8)]], ![[[20], [24], [20, 136]], [], [[48]], [[6], [72], [6, 136]]]⟩
def k136_0 : Cache := ![(recBits% 11 0x1a1d43686509a1141e82ad45a4b45562ab552a5d4b295512a1d431e43c6788f096c2d65a4b41572ac554aa14828e518a28f21e23c0660cb1902dc5b0b51682b8568ac1562a8548a814e2985287c0f21983205e0b816c2d0590ac1541a8330640c41802e05a0841001f03c0700d81a0260480880f),(recBits% 11 0x1a1942e85509a0f41a82ad45a6b49682ac556aa95429752ca5144a8850e790f19e12d85acb51692b055cab15529251ca30f41e23c0660cb1902e05b8b51682b4558aa1502985287c0f61e83c8780d019c330640ba1702d85a0b21602b0550680cc190310600bc1702d0420800f81e03a0700d81a0320480880f),(recBits% 11 0x1a1d4368650ba1342283d065a6b49682ab554aa55429752ca554a28850ca14f21e13c05b0b51682b0558aa95428e518a28f31e0330648c81702dc5a8b415c2b4558aa1522a0530a50f81ec3d0780d01983205e0ba1702d0590b015c1a8340660c81883005e0b8168220420800f01d03806c0d0190260440800f),(recBits% 11 0x1a1d43285d0aa1141e832d45a6b4968ad0556aa95429852ea5144a8750c78cf11e13c05acb51572aa550a414728c3d0798f21e23c0660cb1943205b8b51682b8560ab1542a4540a70f81ec3d0780d019c328640b816c2d0590b01581b0340640c41802f04407c0e81c03404c08810)]
theorem table136_0 : correct roots z136.1 d136_0 k136_0 = true := by decide +kernel
theorem single136_0 : fast roots z136.1 z136.2 d136_0 k136_0 1 = true := by decide +kernel
def q136_0 := quick z136.1 z136.2 d136_0 k136_0 2
theorem step136_0_0 : (pairRows.take 40).all q136_0 = true := by decide +kernel
theorem step136_0_1 : ((pairRows.drop 40).take 40).all q136_0 = true := by decide +kernel
theorem step136_0_2 : (((pairRows.drop 40).drop 40).take 40).all q136_0 = true := by decide +kernel
theorem step136_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q136_0 = true := by decide +kernel
theorem double136_0 : fast roots z136.1 z136.2 d136_0 k136_0 2 = true := by
  change pairRows.all q136_0 = true
  apply joinRows 40 step136_0_0
  apply joinRows 40 step136_0_1
  apply joinRows 40 step136_0_2
  exact step136_0_3
theorem checked136_0 : check roots z136.1 z136.2 d136_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table136_0 single136_0 double136_0
theorem pass136 : certify roots z136.1 z136.2 d136_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked136_0,Bool.and_self]
  · decide +kernel
theorem ready136 : ready (base roots) (OddTwo.Small.colour z136.1) z136.2 := word lab tri pass136
def z137 : ℕ × Shade := ((recBits% 11 0x3a0218c3081701a02c046129092022244284902a0430260091120226418828c214624848890114224430840c21402484808e0a8148280480680c00e), 3)
def d137_0 : Data := ⟨![[(5, 2), (2, 6), (1, 1), (8, 4), (3, 0)], [(8, 5), (6, 1), (1, 0), (7, 7), (0, 2)], [(6, 7), (4, 6), (8, 2), (7, 0), (3, 4)], [(7, 8), (5, 0), (8, 6), (4, 7), (2, 2)]], ![[[34]], [[257]], [[24], [136], [136, 257]], [[36], [36, 136], [36, 258]]]⟩
def k137_0 : Cache := ![(recBits% 11 0x1a1d42e85509a0f41a82ad45a6b4968ad0556aa95429852ca5144a8850ea19429e43c6788f096b2d45a4b41582ae558aa14929051ca28f41e43c4658ca1922e05b8b615c2b4548a814e2983d87a0f21a0338640bc1742d85a0b21602b8560aa0d4198320600b8168220420780e01b03204c0800f),(recBits% 11 0xd0ea1b42e83d065a8b4968aac554aa55429852ca554a28750ca14f21e33c4780b616b2d4560ab9562a8520a39451e83cc790f11e0330658ca1923205c0b616a2d0570ad1562a8540a714c1ec3d0790f01a0338660c81782e85b0b41602b8560aa0d8198320600bc1682204207c0e01a0320480800f),(recBits% 11 0x343a86d0ba15426845065a8b49682aa550a594aa94512a1d432853c878cf11e12d65a8b49582ae558aa94929051c798f21e032c650c91902e05b8b616a2b8568ac1542a4540a714c2943d8780d019c330640bc1742e05a0b21602b85506a0d01983005e0b8168220420800f81e03a06c0d0190240440800f),(recBits% 11 0x1a1d43685d09a0d4156a2d25a2ab155aa952ea594aa89510a1d431e43c6788f016c2d65a8b49682ae558aa949290518a28f41e43c0660cb1942d85a0ae15a2a8548a814e2943d0790f0198328640bc1702d85a0b215c2b0360680cc190310600bc1702d0420800f81e03806c0c8130240440800f)]
theorem table137_0 : correct roots z137.1 d137_0 k137_0 = true := by decide +kernel
theorem single137_0 : fast roots z137.1 z137.2 d137_0 k137_0 1 = true := by decide +kernel
def q137_0 := quick z137.1 z137.2 d137_0 k137_0 2
theorem step137_0_0 : (pairRows.take 40).all q137_0 = true := by decide +kernel
theorem step137_0_1 : ((pairRows.drop 40).take 40).all q137_0 = true := by decide +kernel
theorem step137_0_2 : (((pairRows.drop 40).drop 40).take 40).all q137_0 = true := by decide +kernel
theorem step137_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q137_0 = true := by decide +kernel
theorem double137_0 : fast roots z137.1 z137.2 d137_0 k137_0 2 = true := by
  change pairRows.all q137_0 = true
  apply joinRows 40 step137_0_0
  apply joinRows 40 step137_0_1
  apply joinRows 40 step137_0_2
  exact step137_0_3
theorem checked137_0 : check roots z137.1 z137.2 d137_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table137_0 single137_0 double137_0
theorem pass137 : certify roots z137.1 z137.2 d137_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked137_0,Bool.and_self]
  · decide +kernel
theorem ready137 : ready (base roots) (OddTwo.Small.colour z137.1) z137.2 := word lab tri pass137
def z138 : ℕ × Shade := ((recBits% 11 0x3a0b40542a830c603b084828851020640a810c11222424808990620830c4808910a210310520a0128248480540a0120190300580700d), 5)
def d138_0 : Data := ⟨![[(1, 4), (4, 1), (6, 2), (7, 6), (8, 7)], [(4, 3), (8, 4), (5, 6), (2, 7), (7, 8)], [(7, 4), (3, 6), (8, 3), (6, 0), (0, 2)], [(1, 8), (5, 7), (2, 6), (6, 3), (8, 1)]], ![[[18], [144], [144, 258]], [[48], [5, 48]], [[136], [17, 136]], [[6], [36], [68]]]⟩
def k138_0 : Cache := ![(recBits% 11 0x34368650ba1141e835055a8b41562aa552aa14c29652aa5143a8650a790f19e12d65a4b41582ae554aa149290518a28f41e63c8780cc196328648c81702dc5b0b415c2b4558a915029c530a50f81ec3d0680ce1983205d0b81642c0570aa0d81a8340660c41802f05a0881082003e0740e01b03404c08810),(recBits% 11 0x343a86d0ca1542283d055a6b4968aab554aa54b295528a1d432853c878cf016c2d45a4b41562aa550a494828e518a28f31e2330658c91902e05a8b415c2b4558aa1522a05307c0f61e8340660ca1782e05b0b21602b85606c0d41a0330640c41802f05c0b41102003e0740d8190260480800f),(recBits% 11 0x343a85d0aa1141a82ad35a4b45562ab530a594aa8850ea18f21e23c25b0b51682b0558aa95428e518a28f41e63c8788f0198328640b816e2d85a8b415a2b0558aa1502985287c0f61e8340670cc1943205e0ba1702d85a0ae1582a83606a0d01903005e0b41102103e0780e01b0340480880f),(recBits% 11 0x1a1b43285d08a0f4196a2d35a4b45682ac554aa55429852ea554a289510a1d429e43c4780b616a2d0560aa94928e518a28f41e63c8660cb1943205b8b415c2b4560a914e2943e07b0f41e43c0680ce1943205e0ba1702c8580ae1582a83606a0d01983005e0b81682203e0740e01a03204c09010)]
theorem table138_0 : correct roots z138.1 d138_0 k138_0 = true := by decide +kernel
theorem single138_0 : fast roots z138.1 z138.2 d138_0 k138_0 1 = true := by decide +kernel
def q138_0 := quick z138.1 z138.2 d138_0 k138_0 2
theorem step138_0_0 : (pairRows.take 40).all q138_0 = true := by decide +kernel
theorem step138_0_1 : ((pairRows.drop 40).take 40).all q138_0 = true := by decide +kernel
theorem step138_0_2 : (((pairRows.drop 40).drop 40).take 40).all q138_0 = true := by decide +kernel
theorem step138_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q138_0 = true := by decide +kernel
theorem double138_0 : fast roots z138.1 z138.2 d138_0 k138_0 2 = true := by
  change pairRows.all q138_0 = true
  apply joinRows 40 step138_0_0
  apply joinRows 40 step138_0_1
  apply joinRows 40 step138_0_2
  exact step138_0_3
theorem checked138_0 : check roots z138.1 z138.2 d138_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table138_0 single138_0 double138_0
theorem pass138 : certify roots z138.1 z138.2 d138_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked138_0,Bool.and_self]
  · decide +kernel
theorem ready138 : ready (base roots) (OddTwo.Small.colour z138.1) z138.2 := word lab tri pass138
def z139 : ℕ × Shade := ((recBits% 11 0x350aa0d408650c205c056109051122142481902a043026009111320c410610c014624848890112218308600a4144250470540a4140240320600700d), 7)
def d139_0 : Data := ⟨![[(3, 2), (6, 6), (7, 3), (4, 0), (8, 1)], [(8, 3), (7, 5), (1, 0), (6, 2), (5, 6)], [(0, 3), (7, 8), (8, 6), (5, 1), (6, 0)], [(3, 0), (1, 5), (2, 2), (8, 4), (4, 1)]], ![[[24], [136], [144]], [[34], [96]], [[96], [96, 136], [96, 258]], [[18], [5, 18]]]⟩
def k139_0 : Cache := ![(recBits% 11 0x34368650ba1542283d065a8b45562ab530a5d4aa94512a21432853c878cf016c2d65a8ac1572ac550a494828e5147a0f21e23c0660cb1943245c0b716c2d45a0ae15a2b0558a915029c530a50f81e4340660c81782e05b0b41642b8560aa0d81a8340660c01782e0440840f81e03a06c0d0190260480880f),(recBits% 11 0x68750da1742683d065a8b49682ab554aa14c29752ca5144a8850ea14f11e12d85a8b49682b0558aa95429251ca28f31e43c0658ca1923205b8b616a2d0558aa15029c530a50f81ec3d0790ce198328640bc1742d85a0b21602b8560aa0d81a8330640c41802f05c0b41102103e0740e01a0320480800f),(recBits% 11 0x1a1d43685509a114196a2d35a4b41562ab550a614ba96528a25442873c4784b596a2d25a0ab9562a8520a39461e83c8788f0198328640b816c2d45a0ae1582ac550a914e2983e07b0f41e4340670ca1902f05d0b816c2d0590b015c1b0350680cc1903105e0b81102104007c0e01b03404c09010),(recBits% 11 0x343a8650aa1341a82ad35a2b41562ab554aa54c295528a254428750ca14f21e33c4784f016c2d45a4ac1572aa550a494828e514798f21e0330658ca1922e05b8b51682b8568aa15229c530a50f61e83c8670ca1902e05a0b015c2b05506c0d41a03005e0b81102103c0740e01a0260480880f)]
theorem table139_0 : correct roots z139.1 d139_0 k139_0 = true := by decide +kernel
theorem single139_0 : fast roots z139.1 z139.2 d139_0 k139_0 1 = true := by decide +kernel
def q139_0 := quick z139.1 z139.2 d139_0 k139_0 2
theorem step139_0_0 : (pairRows.take 40).all q139_0 = true := by decide +kernel
theorem step139_0_1 : ((pairRows.drop 40).take 40).all q139_0 = true := by decide +kernel
theorem step139_0_2 : (((pairRows.drop 40).drop 40).take 40).all q139_0 = true := by decide +kernel
theorem step139_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q139_0 = true := by decide +kernel
theorem double139_0 : fast roots z139.1 z139.2 d139_0 k139_0 2 = true := by
  change pairRows.all q139_0 = true
  apply joinRows 40 step139_0_0
  apply joinRows 40 step139_0_1
  apply joinRows 40 step139_0_2
  exact step139_0_3
theorem checked139_0 : check roots z139.1 z139.2 d139_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table139_0 single139_0 double139_0
theorem pass139 : certify roots z139.1 z139.2 d139_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked139_0,Bool.and_self]
  · decide +kernel
theorem ready139 : ready (base roots) (OddTwo.Small.colour z139.1) z139.2 := word lab tri pass139
def batch : Palette := [z136, z137, z138, z139]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready136
  · exact ready137
  · exact ready138
  · exact ready139
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B136

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B140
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

def z140 : ℕ × Shade := ((recBits% 11 0xe82a830c61840b808c2120a40426819021832444808911120c288508a01242404508910a210310610a01282404608a110150270340640c015), 5)
def d140_0 : Data := ⟨![[(7, 2), (8, 7), (6, 0), (1, 3), (0, 6)], [(6, 3), (7, 7), (1, 2), (4, 4), (3, 1)], [(8, 0), (5, 2), (2, 4), (6, 7), (7, 6)], [(4, 8), (3, 2), (8, 6), (5, 1), (2, 0)]], ![[[3]], [[10], [144], [10, 144]], [[68], [48, 68]], [[20], [24], [48]]]⟩
def k140_0 : Cache := ![(recBits% 11 0x1a1d43285508a0f4156a2d25a2ab155aa9530a5d4b295510a1d431e43c6784f016c2d65a4b41572aa550a414628a3d0798f11e0330658ca1902e05b8b616a2d0560ab15429c530a50f61e83c8780d019c330650c81782e05b0b41602b85506c0d0198320600bc1702d0440800f01c0360680800f),(recBits% 11 0x1a1d43685d0aa1141e835055a8b4955aaa550a614ba96528a254428750a790f19e23c25acb51692b055cab15529251ca30f41e43c4780cb1943205c0b716c2d45a0ae15a2ac550a915029c5307a0f21e0330650c81782d85a0b215c2a8330640c01782e05a0881081e03a0700d0190260480800f),(recBits% 11 0x68750da1942e84d08a0f41969ad25a2b4155aaa552a5d4aa94510a1d432853c8788f016c2d45a4b41552a8524a31451e83cc790cc1943205c0b71682b4560aa1522a0538a50f61e83c8780d019c328640bc1742e05b0b41642b8560aa0d81a8330640c41802f05c0b41101f03c0740e01902604808810),(recBits% 11 0xd0ea1b42e84d06a0ab5169ad25a2aad552a852ea594aa89510a1d432853c8788f096c2d65a8b41572aa550a494828e518a28f21e2330650c816c2d45a0ae1562a8548a714c2943e07b0cc1942f05d0b816c2c8580ae1581b0350680c81883005e0841001f03c0700d8190240440800f)]
theorem table140_0 : correct roots z140.1 d140_0 k140_0 = true := by decide +kernel
theorem single140_0 : fast roots z140.1 z140.2 d140_0 k140_0 1 = true := by decide +kernel
def q140_0 := quick z140.1 z140.2 d140_0 k140_0 2
theorem step140_0_0 : (pairRows.take 40).all q140_0 = true := by decide +kernel
theorem step140_0_1 : ((pairRows.drop 40).take 40).all q140_0 = true := by decide +kernel
theorem step140_0_2 : (((pairRows.drop 40).drop 40).take 40).all q140_0 = true := by decide +kernel
theorem step140_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q140_0 = true := by decide +kernel
theorem double140_0 : fast roots z140.1 z140.2 d140_0 k140_0 2 = true := by
  change pairRows.all q140_0 = true
  apply joinRows 40 step140_0_0
  apply joinRows 40 step140_0_1
  apply joinRows 40 step140_0_2
  exact step140_0_3
theorem checked140_0 : check roots z140.1 z140.2 d140_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table140_0 single140_0 double140_0
theorem pass140 : certify roots z140.1 z140.2 d140_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked140_0,Bool.and_self]
  · decide +kernel
theorem ready140 : ready (base roots) (OddTwo.Small.colour z140.1) z140.2 := word lab tri pass140
def z141 : ℕ × Shade := ((recBits% 11 0x3a06a154086702a04c0880c90110a204248450398324244888910208308608c01442804808a0c41842904908a1101402604a0900c81802c0500700d), 1)
def d141_0 : Data := ⟨![[(3, 0), (2, 2), (6, 6), (1, 8), (7, 5)], [(7, 4), (4, 0), (6, 3), (8, 6), (0, 2)], [(5, 3), (1, 5), (8, 0), (6, 4), (7, 7)], [(4, 8), (5, 6), (3, 4), (8, 3), (2, 0)]], ![[[72], [132], [72, 129]], [[17], [257], [17, 132]], [[34], [258], [96, 258]], [[20], [24], [6, 24]]]⟩
def k141_0 : Cache := ![(recBits% 11 0x1a1d43285d0aa1342283d06a0ab4d692d15a0aad552a952ea5143a8650a790f09e02d85acac1572a8524a414628a3d0798f21e23c0658ca1922e05b8b61682b8560ab1542a4540a714c1f03d8790d019c330640bc1702d0590b015c2b05506c0d0198310600bc170220400780e01b03204c0800f),(recBits% 11 0x1a1d43285d0aa0f4196a2d35a4ab155aa9530a594aa8850ea18f21e33c2780b59692d0560ab9552a8520a31451e83cc790f019832c650c91902e05b8b616a2d0570ad1582ac540a714a1f03d0780d019c3305d0b81682c05506c0d41a0330640c01782e05a0881081f03c0700d81a0320440800f),(recBits% 11 0xd0da15426835055a6b4968ad0556aa954a9752ca554a28850ea19429e43c4784b616a2d25a0ab1552a8524a394628a3cc790f119832c650b816e2d85a8ae1582a4540a60f81ec3d0790f01a0330650c81782e85c0b41642c0570ac0d81a8340640c01782e05a0881082003a0700d8190260480880f),(recBits% 11 0x68750ca1742a84d06a0ab5169ad25a2ab154aa852ea594a289510a1d431e43c6788b616b2d25a0ab9562aa550a494828e518a28f41e63c8660cb1902dc5b0b415c2b4550a814e2943e07b0ce1942f05d0b816c2c8570ac0d81a8330640c41802e05a0800f81e03806c0d0190260480880f)]
theorem table141_0 : correct roots z141.1 d141_0 k141_0 = true := by decide +kernel
theorem single141_0 : fast roots z141.1 z141.2 d141_0 k141_0 1 = true := by decide +kernel
def q141_0 := quick z141.1 z141.2 d141_0 k141_0 2
theorem step141_0_0 : (pairRows.take 40).all q141_0 = true := by decide +kernel
theorem step141_0_1 : ((pairRows.drop 40).take 40).all q141_0 = true := by decide +kernel
theorem step141_0_2 : (((pairRows.drop 40).drop 40).take 40).all q141_0 = true := by decide +kernel
theorem step141_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q141_0 = true := by decide +kernel
theorem double141_0 : fast roots z141.1 z141.2 d141_0 k141_0 2 = true := by
  change pairRows.all q141_0 = true
  apply joinRows 40 step141_0_0
  apply joinRows 40 step141_0_1
  apply joinRows 40 step141_0_2
  exact step141_0_3
theorem checked141_0 : check roots z141.1 z141.2 d141_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table141_0 single141_0 double141_0
theorem pass141 : certify roots z141.1 z141.2 d141_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked141_0,Bool.and_self]
  · decide +kernel
theorem ready141 : ready (base roots) (OddTwo.Small.colour z141.1) z141.2 := word lab tri pass141
def z142 : ℕ × Shade := ((recBits% 11 0x1d030ca18c30815011853084829011121040c814c112224244482904184304600a1140248480870c014c2504908c0ac128190300380680c), 3)
def d142_0 : Data := ⟨![[(6, 8), (7, 7), (8, 5), (5, 1), (2, 6)], [(8, 6), (7, 8), (6, 1), (3, 5), (1, 2)], [(4, 2), (0, 5), (5, 6), (8, 8), (7, 0)], [(3, 0), (2, 4), (4, 5), (6, 7), (1, 1)]], ![[[36], [132]], [[10], [72], [10, 257]], [[33], [129], [20, 129]], [[24], [24, 68], [24, 96]]]⟩
def k142_0 : Cache := ![(recBits% 11 0x68750da1742a84d06a0ab5169ad25a0ab155aaa550a594a28850ea14f21e23c25acb51692ae558aa94929051ca30f41e43c0660ca1923205a8b415c2b0558aa15229c5307c0f41e43c0670cc1942e85c0b61682c8580ae1582a83606a0d0198310600bc1702d0420800f81e03806c0d0190260480880f),(recBits% 11 0x686d0ca17426845065a8b4d692d0558aa95429852ea5144a8850e790f19e13c05b0b49572aa550a494828c5147a0f31e43c4780cc194324640b816c2d45a0ad1582ac550a915029c5287c0f21e0340670cc1902e85c0b61642c0570ac1541a03205e0b81682104007c0f01d03806c0d0190240440800f),(recBits% 11 0x343a8650ba1542683d055a6b4968aab554aa55429752ca554a28850a790f19e13c05b0b59692d0560ab9562aa524a414728a3d0798f119832c648c81702dc5a0ad1562a8548a50f81ec3d0790d01983285e0ba16c2c8580ae0d81a0330640c41802f0440841001f03c0700d8190260480880f),(recBits% 11 0x1a1b43285508a0f41a82ad45a6b45682ac556aa94ba96528a254428750ca14f21e23c05b0b51692b0558aa14928e518a28f41e23c0660cb1943245c0b71682b4560ab1522a0538a614a1ec3c8680ce1902e85b0b41642c05506a0d0198310600bc170210400780e81c0360440800f)]
theorem table142_0 : correct roots z142.1 d142_0 k142_0 = true := by decide +kernel
theorem single142_0 : fast roots z142.1 z142.2 d142_0 k142_0 1 = true := by decide +kernel
def q142_0 := quick z142.1 z142.2 d142_0 k142_0 2
theorem step142_0_0 : (pairRows.take 40).all q142_0 = true := by decide +kernel
theorem step142_0_1 : ((pairRows.drop 40).take 40).all q142_0 = true := by decide +kernel
theorem step142_0_2 : (((pairRows.drop 40).drop 40).take 40).all q142_0 = true := by decide +kernel
theorem step142_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q142_0 = true := by decide +kernel
theorem double142_0 : fast roots z142.1 z142.2 d142_0 k142_0 2 = true := by
  change pairRows.all q142_0 = true
  apply joinRows 40 step142_0_0
  apply joinRows 40 step142_0_1
  apply joinRows 40 step142_0_2
  exact step142_0_3
theorem checked142_0 : check roots z142.1 z142.2 d142_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table142_0 single142_0 double142_0
theorem pass142 : certify roots z142.1 z142.2 d142_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked142_0,Bool.and_self]
  · decide +kernel
theorem ready142 : ready (base roots) (OddTwo.Small.colour z142.1) z142.2 := word lab tri pass142
def z143 : ℕ × Shade := ((recBits% 11 0x1d01506a040980cc2984b084448810921140e60491121226410610c1146248430840c4148288500961141402604a0900d01802a0500700d), 6)
def d143_0 : Data := ⟨![[(6, 4), (8, 8), (4, 5), (5, 3), (7, 2)], [(4, 1), (1, 4), (6, 0), (8, 5), (3, 3)], [(8, 7), (6, 5), (3, 2), (7, 3), (2, 1)], [(0, 0), (1, 3), (7, 4), (2, 2), (5, 7)]], ![[[96], [18, 96]], [[10], [24]], [[136], [20, 136]], [[5], [34], [36]]]⟩
def k143_0 : Cache := ![(recBits% 11 0x1a1b43285509a1141d69ad15a0aad54aa852ea594aa94510a1d429e23c25b0b596a2d2560ab956292520a39461e83c4780cc1943205c0b616a2b8560ab1542a4530a50f81ec3c8680ce1943205e0ba1682c0560aa0d81a8340660c81883005e0b81682204207c0f01d0360680c8130240440800f),(recBits% 11 0xd0ea1942a84d07a0ab5169ad1554aa55429852ea594aa94512a2143a8650a790f19e13c05acb49682b055caa954292520a30f41e63c8788cb194324640b816e2d85a0ae15a2a8548a714c2943d87a0d019c330650bc1742e0590b015c2b0350680c01782e05a0881001e03806c0d0190260480880f),(recBits% 11 0x343a86d0ba1342283d065a8b4968ad0558aa14b295528a2543a8650a790f19e02d85acb41572ac550a414728a3d0798f21e23c0660cb1923205b8b616a2d0570ad1582ac550a915029c5287c0f61e43c0670cc1942f05d0b816c2d0590b01582a8350660c81883005c0841001e0360680c8130240440800f),(recBits% 11 0x343a8650aa13422832d45a6b45562ab552aa14c295528a25442863c4784f016c2d65a8b49682b0558aa954292520a39461e63c8788f0196328648c816a2d0568ac15029c5307c0f61e43c0660ca1902f05d0b81682c8570ac0d81a8340640c01782e0440800f01d03604c09011)]
theorem table143_0 : correct roots z143.1 d143_0 k143_0 = true := by decide +kernel
theorem single143_0 : fast roots z143.1 z143.2 d143_0 k143_0 1 = true := by decide +kernel
def q143_0 := quick z143.1 z143.2 d143_0 k143_0 2
theorem step143_0_0 : (pairRows.take 40).all q143_0 = true := by decide +kernel
theorem step143_0_1 : ((pairRows.drop 40).take 40).all q143_0 = true := by decide +kernel
theorem step143_0_2 : (((pairRows.drop 40).drop 40).take 40).all q143_0 = true := by decide +kernel
theorem step143_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q143_0 = true := by decide +kernel
theorem double143_0 : fast roots z143.1 z143.2 d143_0 k143_0 2 = true := by
  change pairRows.all q143_0 = true
  apply joinRows 40 step143_0_0
  apply joinRows 40 step143_0_1
  apply joinRows 40 step143_0_2
  exact step143_0_3
theorem checked143_0 : check roots z143.1 z143.2 d143_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table143_0 single143_0 double143_0
theorem pass143 : certify roots z143.1 z143.2 d143_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked143_0,Bool.and_self]
  · decide +kernel
theorem ready143 : ready (base roots) (OddTwo.Small.colour z143.1) z143.2 := word lab tri pass143
def batch : Palette := [z140, z141, z142, z143]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready140
  · exact ready141
  · exact ready142
  · exact ready143
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B140
