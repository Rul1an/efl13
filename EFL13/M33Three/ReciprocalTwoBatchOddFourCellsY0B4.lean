module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y0.B4
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [7, 200, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z4 : ℕ × Shade := ((recBits% 11 0x740d4384508608c108110192124042482904a0430044888109210414610c118028849091114220428840c21802484608a0c0158260480780e81c), 1)
def d4_0 : Data := ⟨![[(6, 6), (4, 4), (8, 7), (7, 8), (1, 0)], [(8, 0), (6, 4), (3, 2), (7, 7), (5, 8)], [(2, 8), (1, 4), (6, 7), (8, 5), (0, 0)], [(0, 8), (3, 7), (5, 0), (7, 3), (2, 2)]], ![[[130], [48, 130], [130, 257]], [[40]], [[68], [257], [68, 257]], [[33]]]⟩
def k4_0 : Cache := ![(recBits% 11 0x69652ba534628bd15a2943685d0aa1342282ad45a4b414c296528a3145a8950ea19429e43c6788f09582ae558aa94d29852ca494828e5187a0f31e0330658ca1902e05b8b616a2b4560ab1542a4540a714c2943e07b0f41e0338660c81742e05a0b21602b84007e0f81e83c0680cc190310600bc1702d),(recBits% 11 0x1a594ae94d18a2f45a8ad0ea1b43285d09a1141d6a2d25a2b414c296528a394628b514a2543a8650a78cf11e02b055cab15429c534a614a292520a28f21e23c0658c816e2d85a8b415a2b0558aa15029c530a50f81ec3c8780d019c330650bc1742d85a0b21602b8560aa1001f83d0780d4198320620c01702d),(recBits% 11 0x1a594aa94d28a3145a8ad0ea1942a83d055a8b4968ad0530a5d4b28e51aa314528850ea19429e43c6784f01582aa538a694a290518a28f41e63c4780cc196328640b816e2d85a8ae1582a8540a714c2943e07b0f41e43c0670cc1942f05d0b81682c0570ac1542003f07c0f41b0350680bc1702d),(recBits% 11 0x34b295d2aa5145a8ad14a1d4368650ba1542684507a0cb51692d15a0a594aa9451ca3145a8a512a1d431e43c6784f01572ac554aa14e29852ca514828e5187a0f31e0330658c816e2d45a0ae15a2ac550a914c1f03d0780ce1943205d0b816c2d0590b015c2b03f07c0f01b0350680c41802f)]
theorem table4_0 : correct roots z4.1 d4_0 k4_0 = true := by decide +kernel
theorem single4_0 : fast roots z4.1 z4.2 d4_0 k4_0 1 = true := by decide +kernel
def q4_0 := quick z4.1 z4.2 d4_0 k4_0 2
theorem step4_0_0 : (pairRows.take 40).all q4_0 = true := by decide +kernel
theorem step4_0_1 : ((pairRows.drop 40).take 40).all q4_0 = true := by decide +kernel
theorem step4_0_2 : (((pairRows.drop 40).drop 40).take 40).all q4_0 = true := by decide +kernel
theorem step4_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q4_0 = true := by decide +kernel
theorem double4_0 : fast roots z4.1 z4.2 d4_0 k4_0 2 = true := by
  change pairRows.all q4_0 = true
  apply joinRows 40 step4_0_0
  apply joinRows 40 step4_0_1
  apply joinRows 40 step4_0_2
  exact step4_0_3
theorem checked4_0 : check roots z4.1 z4.2 d4_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4_0 single4_0 double4_0
theorem pass4 : certify roots z4.1 z4.2 d4_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked4_0,Bool.and_self]
  · decide +kernel
theorem ready4 : ready (base roots) (OddTwo.Small.colour z4.1) z4.2 := word lab tri pass4
def z5 : ℕ × Shade := ((recBits% 11 0x741d4184504a08c0a8110112021241482502a0430460489110212420838c2182300510a0122240430610c014c250460880c01482604a0780e81c), 3)
def d5_0 : Data := ⟨![[(0, 0), (3, 7), (1, 1), (7, 2), (6, 4)], [(3, 8), (2, 2), (6, 7), (8, 0), (5, 1)], [(4, 0), (5, 2), (7, 5), (8, 7), (6, 1)], [(4, 6), (1, 8), (0, 2), (7, 7), (2, 0)]], ![[[10], [10, 33], [10, 65]], [[12]], [[48], [144], [48, 68]], [[20], [130]]]⟩
def k5_0 : Cache := ![(recBits% 11 0x1a574aa94518a2f45a8ad14a1d43685d0aa13422832d45a2b414b295528a3945a8a512a1d431e33c4784f01572ac554aa14d296528a414728c3d0798f21e0330658ca1902e05b8b616a2d0570ad1562a0538a60f81ec3d0780d019c330650c81742d85a0b21602b8560800fc1e0360640c41802f),(recBits% 11 0x69652aa534628b514a1d43285d0aa0f41a82ad35a4b456829852ea594a28e51aa3145a8a512a2143a8650a78cf09e02b055caa14e29a52ca5149290518798f11e032c650c916e2d85a0ac1562a8540a714c2943e07b0f41e4340670cc1782e85c0b61682c8580ae1582a83f07c0d81a8340620c01782e),(recBits% 11 0x69652aa534a28c516a2b4528750ba1541e835055a6b454c29752aa514728d516a2944a8850ca14f19e23c055caa95429a530a594a29051ca31451e83c8660cb1902e05b8b61682b8568ac1522a0538a50f81ec3d0790d019c330650bc1742e05b0b21602b03f07c0f41e03606a0d0190310600bc1702d),(recBits% 11 0x34b295d2aa534a28bd16a2b43a86d0ca1542684506a0ab51692d152ca554a28e518a25432853c878cf11e12ae558aa95429c534a614a292520a28f41e43c4660cb194324640b716c2d45a0ad1582a8548a814c2943e07b0f41e4338660bc1742e0590b01581f83e07a0f01b0350640c41802e)]
theorem table5_0 : correct roots z5.1 d5_0 k5_0 = true := by decide +kernel
theorem single5_0 : fast roots z5.1 z5.2 d5_0 k5_0 1 = true := by decide +kernel
def q5_0 := quick z5.1 z5.2 d5_0 k5_0 2
theorem step5_0_0 : (pairRows.take 40).all q5_0 = true := by decide +kernel
theorem step5_0_1 : ((pairRows.drop 40).take 40).all q5_0 = true := by decide +kernel
theorem step5_0_2 : (((pairRows.drop 40).drop 40).take 40).all q5_0 = true := by decide +kernel
theorem step5_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q5_0 = true := by decide +kernel
theorem double5_0 : fast roots z5.1 z5.2 d5_0 k5_0 2 = true := by
  change pairRows.all q5_0 = true
  apply joinRows 40 step5_0_0
  apply joinRows 40 step5_0_1
  apply joinRows 40 step5_0_2
  exact step5_0_3
theorem checked5_0 : check roots z5.1 z5.2 d5_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table5_0 single5_0 double5_0
theorem pass5 : certify roots z5.1 z5.2 d5_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked5_0,Bool.and_self]
  · decide +kernel
theorem ready5 : ready (base roots) (OddTwo.Small.colour z5.1) z5.2 := word lab tri pass5
def z6 : ℕ × Shade := ((recBits% 11 0xe81a85506a04228410260440664090d092114208290411222042884905208308608a212224044086108184300520921101903104c0941201f), 0)
def d6_0 : Data := ⟨![[(8, 1), (0, 6), (3, 2), (6, 8), (7, 4)], [(7, 6), (1, 7), (6, 4), (0, 2), (3, 8)], [(4, 5), (8, 8), (1, 4), (5, 7), (2, 2)], [(5, 8), (6, 2), (2, 1), (8, 6), (7, 3)]], ![[[257]], [[9], [66], [9, 66]], [[18], [20]], [[36], [36, 66]]]⟩
def k6_0 : Cache := ![(recBits% 11 0x69652ba534628bd16a2b43a86d0ca1742283ad25a2b414ba9652aa5146a8c516a294428750a790f11e13c0560ab1552a8538a614a29251ca28f41e63c8780cb1923205c0b716c2d45a0ae15a2b0558a915029c5287c0f61e43c0670cc1943205e0ba16c2d0590b015c2003f0780d81a8330640c41802d),(recBits% 11 0x1a574aa94d28a3145e8b515a2943a86d0ca15426835055a6b4968a9852ea594728d518a2543a863c878cf09e02b055caa95429c534a494628a3d0798f21e232c648c81702dc5b0b51682b8568ac1542a4538a614a1ec3d0790f01a0338650c81782e05a0b215c2b05507e0f81e8350680c81782d),(recBits% 11 0xd2ca574aa8bd16a2943a86d0aa1342282ad45a6b494b295528a3946a8b512a2143a8650a790f11e13c055cab15529c534a594a292520a394628a3d0790f1198324640b616a2d0570ab1542a4538a60f81ec3d0790ce1942e85b0b21602b85607e0f81e83c06c0d4198320620bc1702d),(recBits% 11 0xd2ca554a694518a2b4528650ba1542683d06a0ab4d692d152ea554a28d518a2d4528850ea19429e43c6788ac1572a8538a614a29051ca28f41e43c4660cb1943245b8b515c2b4558a915029c5307b0f41e43c0680ce1943205e0ba1702d0590b01582a84007a0f01b0350680cc190310600bc1702d)]
theorem table6_0 : correct roots z6.1 d6_0 k6_0 = true := by decide +kernel
theorem single6_0 : fast roots z6.1 z6.2 d6_0 k6_0 1 = true := by decide +kernel
def q6_0 := quick z6.1 z6.2 d6_0 k6_0 2
theorem step6_0_0 : (pairRows.take 40).all q6_0 = true := by decide +kernel
theorem step6_0_1 : ((pairRows.drop 40).take 40).all q6_0 = true := by decide +kernel
theorem step6_0_2 : (((pairRows.drop 40).drop 40).take 40).all q6_0 = true := by decide +kernel
theorem step6_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q6_0 = true := by decide +kernel
theorem double6_0 : fast roots z6.1 z6.2 d6_0 k6_0 2 = true := by
  change pairRows.all q6_0 = true
  apply joinRows 40 step6_0_0
  apply joinRows 40 step6_0_1
  apply joinRows 40 step6_0_2
  exact step6_0_3
theorem checked6_0 : check roots z6.1 z6.2 d6_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table6_0 single6_0 double6_0
theorem pass6 : certify roots z6.1 z6.2 d6_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked6_0,Bool.and_self]
  · decide +kernel
theorem ready6 : ready (base roots) (OddTwo.Small.colour z6.1) z6.2 := word lab tri pass6
def z7 : ℕ × Shade := ((recBits% 11 0x1d05a07405438230420440680ac859024142484105a043046048810920c410610c0140244428840c414828850094124190310540a01381e), 1)
def d7_0 : Data := ⟨![[(1, 7), (6, 0), (2, 8), (8, 5), (5, 4)], [(4, 3), (7, 6), (6, 4), (0, 2), (3, 7)], [(3, 2), (7, 0), (1, 3), (6, 7), (8, 4)], [(0, 7), (8, 2), (5, 8), (7, 4), (2, 0)]], ![[[34], [34, 132], [34, 260]], [[24], [144], [24, 257]], [[66], [264], [66, 264]], [[36]]]⟩
def k7_0 : Cache := ![(recBits% 11 0x34b295528a314568a50ea1942e84d07a0d4156a2d35a4b456829852aa514728d516a254428750ca14f19e23c0560ab95429c534a614928e514790f11e032c650c91902dc5a8b415a2b0540a714c2943d87a0f21e0340670ca1782e85c0b61642c0570aa1001f83d0780d81a0330620c01702d),(recBits% 11 0x34ae95529a514628bd16a2b43a86d0ca1742a84d07a0ab516929852ea594a28e51aa314528950ea14f21e33c0560ab9552a8538a594a292518a28f41e63c8788cb194324640b816c2d45a0ae15a2b0558aa15229c5307b0f219c330650bc1742e0590ae1581f83e0780d41a0330640bc1702d),(recBits% 11 0x695d2aa2f4568a50da1742a84507a0d4156a2d35a4a614ba96528a3946a8a512a2143a853c8788f09e02b0558aa95429c52ca494728c5147a0f31e43c4780cc196328648b816e2d85a8ae15a2a8548a814c2943d87a0f21a0330650c81782e85b0b41642c0570aa1001f83e07a0d81a8330620c01782e),(recBits% 11 0x1a574aa94517a2d4528750da1942a84d08a0eb51692d052ca554a28e516a2944a8750c790f19e13c055cab1552a8538a694c294524a414728c3d0798f11e0330658c91902dc5a0ad1562a8548a814c1f03d0790f019c330650bc1742e05b0b41602b85607e0f81e83c06c0d41a0330640c41802e)]
theorem table7_0 : correct roots z7.1 d7_0 k7_0 = true := by decide +kernel
theorem single7_0 : fast roots z7.1 z7.2 d7_0 k7_0 1 = true := by decide +kernel
def q7_0 := quick z7.1 z7.2 d7_0 k7_0 2
theorem step7_0_0 : (pairRows.take 40).all q7_0 = true := by decide +kernel
theorem step7_0_1 : ((pairRows.drop 40).take 40).all q7_0 = true := by decide +kernel
theorem step7_0_2 : (((pairRows.drop 40).drop 40).take 40).all q7_0 = true := by decide +kernel
theorem step7_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q7_0 = true := by decide +kernel
theorem double7_0 : fast roots z7.1 z7.2 d7_0 k7_0 2 = true := by
  change pairRows.all q7_0 = true
  apply joinRows 40 step7_0_0
  apply joinRows 40 step7_0_1
  apply joinRows 40 step7_0_2
  exact step7_0_3
theorem checked7_0 : check roots z7.1 z7.2 d7_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table7_0 single7_0 double7_0
theorem pass7 : certify roots z7.1 z7.2 d7_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked7_0,Bool.and_self]
  · decide +kernel
theorem ready7 : ready (base roots) (OddTwo.Small.colour z7.1) z7.2 := word lab tri pass7
def batch : Palette := [z4, z5, z6, z7]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready4
  · exact ready5
  · exact ready6
  · exact ready7
end EFL13M33Three.QuadNine.OddFour.Cells.Y0.B4
