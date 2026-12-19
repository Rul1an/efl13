module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y0.B12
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

def z12 : ℕ × Shade := ((recBits% 11 0x350a1142184104a0840980d01590b20480845052064086048911122042c610c01442844988a112220428840c61442804a092118228440540a01281c), 2)
def d12_0 : Data := ⟨![[(2, 4), (4, 0), (7, 6), (6, 1), (8, 8)], [(7, 7), (5, 4), (8, 1), (6, 5), (0, 8)], [(7, 8), (2, 6), (1, 3), (3, 1), (0, 4)], [(5, 1), (8, 3), (3, 4), (1, 0), (6, 6)]], ![[[144], [36, 144], [144, 260]], [[129]], [[130], [12, 130], [40, 130]], [[40]]]⟩
def k12_0 : Cache := ![(recBits% 11 0x695d2aa534a28bd16a2b4368650ba15422835055a8b414c29752aa3946a8b512a21432853c8788f09e02b0558aa94c296528a494728a3d0798f21e0330658c91902dc5b0b515c2b4560ab1542a4540a714c2943d87a0f01a0338660bc1742d0590b015c2a84007e0f81b0350680cc190310600bc1702d),(recBits% 11 0x34b295d29a314568a50ea1b42e85508a0d4156a2d35a2a614ba9652aa3946a8c50ea18f21e23c0560ab15529852ca514728c5147a0f21e0330658ca1902dc5b0b415c2b4560a814e2943d87a0f21e0340670cc1943205e0ba1702d85a0b015c2b04007e0f81e83c06c0d0198320600bc1702d),(recBits% 11 0x69652aa534a28c517a2d4528750da1742a84507a0ab51692d1530a5d4b28d516a2143a863c878cf11e13c0560ab9562a8538a694b29051ca31451e83cc790f11e0330650c81702dc5b0ae15a2ac550a814c2943e07a0f21a0338640bc1742d0580ae1582a84007c0f01b0330640bc1702d),(recBits% 11 0xd2ca574a28c517a2d4528750ca1542283d055a8b4d692d1530a5d4b295528a3945a8a512a2143a8650a78cf11e12ae558aa95429852ca514728c5147a0f31e43c4658c91702dc5b0b515c2b0558a915029c3e07b0f21e0340670cc1902e05b0b41642c0570ac1542003d0780d8198320620c01702d)]
theorem table12_0 : correct roots z12.1 d12_0 k12_0 = true := by decide +kernel
theorem single12_0 : fast roots z12.1 z12.2 d12_0 k12_0 1 = true := by decide +kernel
def q12_0 := quick z12.1 z12.2 d12_0 k12_0 2
theorem step12_0_0 : (pairRows.take 40).all q12_0 = true := by decide +kernel
theorem step12_0_1 : ((pairRows.drop 40).take 40).all q12_0 = true := by decide +kernel
theorem step12_0_2 : (((pairRows.drop 40).drop 40).take 40).all q12_0 = true := by decide +kernel
theorem step12_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q12_0 = true := by decide +kernel
theorem double12_0 : fast roots z12.1 z12.2 d12_0 k12_0 2 = true := by
  change pairRows.all q12_0 = true
  apply joinRows 40 step12_0_0
  apply joinRows 40 step12_0_1
  apply joinRows 40 step12_0_2
  exact step12_0_3
theorem checked12_0 : check roots z12.1 z12.2 d12_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table12_0 single12_0 double12_0
theorem pass12 : certify roots z12.1 z12.2 d12_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked12_0,Bool.and_self]
  · decide +kernel
theorem ready12 : ready (base roots) (OddTwo.Small.colour z12.1) z12.2 := word lab tri pass12
def z13 : ℕ × Shade := ((recBits% 11 0x1d05a074042284104e04c0880cc8120a12414820c111122042c8310418028450092120228448870c61482884a092120228440540981281d), 3)
def d13_0 : Data := ⟨![[(0, 1), (1, 0), (2, 7), (5, 2), (8, 6)], [(5, 0), (8, 2), (6, 6), (0, 7), (1, 1)], [(4, 5), (2, 1), (6, 7), (7, 6), (3, 2)], [(6, 2), (4, 4), (8, 1), (7, 8), (3, 7)]], ![[[34]], [[34], [34, 257]], [[20], [144]], [[24], [144], [144, 264]]]⟩
def k13_0 : Cache := ![(recBits% 11 0x1a574aa94d28a2f4568a50da1942a84507a0cb51692d15a0a614ba95528a3946a8c514a25442873c8788f09e02b055caa95429c534a614a292520a39461e83c8788cc194324640b816a2d0560aa15229c5307c0f61e83c8780ce1943205e0ba1682c8580ae1582003f0780d81a8340640c01782e),(recBits% 11 0x69652ba554a28c517a2d45286d0ca1542683d055a8b4d692d0530a5d4b295528a354628b514a2543a863c878cf09582ae554aa14d296528a494628a3cc790f119832c650c91702dc5b0b515a2ac548a714c1f03d87a0f21e0340670ca1902e05b0b41642b8560aa1001f83e07a0d41a0330640c41702d),(recBits% 11 0x1a574aa94d18a2f45a8a50ea1b43285d0aa1342283d06a0ab4968a9852ca514728c516a2543a8650a790f19e13c0560ab95429c534a594a292520a30f41e63c8658ca1923205c0b716c2b8560ab1542a4540a714c2943d87a0f21a03305e0ba16c2c8580ae1581f83e0780d41a0330640bc1702d),(recBits% 11 0xd2ba534a28c515a2943a86d0ba15426845055a8b494c296528a394628b514a2543a8650a790f19e22b055cab15529c530a594929051ca30f41e63c0658ca1923205c0b716c2d45a0ae15a2b0558aa15229c530a50f41e0340670cc1902e85c0b41642c0570aa0fc1f03d0780d41a0320600bc1702d)]
theorem table13_0 : correct roots z13.1 d13_0 k13_0 = true := by decide +kernel
theorem single13_0 : fast roots z13.1 z13.2 d13_0 k13_0 1 = true := by decide +kernel
def q13_0 := quick z13.1 z13.2 d13_0 k13_0 2
theorem step13_0_0 : (pairRows.take 40).all q13_0 = true := by decide +kernel
theorem step13_0_1 : ((pairRows.drop 40).take 40).all q13_0 = true := by decide +kernel
theorem step13_0_2 : (((pairRows.drop 40).drop 40).take 40).all q13_0 = true := by decide +kernel
theorem step13_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q13_0 = true := by decide +kernel
theorem double13_0 : fast roots z13.1 z13.2 d13_0 k13_0 2 = true := by
  change pairRows.all q13_0 = true
  apply joinRows 40 step13_0_0
  apply joinRows 40 step13_0_1
  apply joinRows 40 step13_0_2
  exact step13_0_3
theorem checked13_0 : check roots z13.1 z13.2 d13_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table13_0 single13_0 double13_0
theorem pass13 : certify roots z13.1 z13.2 d13_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked13_0,Bool.and_self]
  · decide +kernel
theorem ready13 : ready (base roots) (OddTwo.Small.colour z13.1) z13.2 := word lab tri pass13
def z14 : ℕ × Shade := ((recBits% 11 0xe82d03a0211c118210260340464490d04a0840a604c01122224408510820e304510a012422c420620c21482804808c1142203004a0900f01d), 3)
def d14_0 : Data := ⟨![[(0, 4), (6, 1), (8, 6), (5, 0), (1, 7)], [(8, 1), (6, 2), (4, 4), (0, 0), (7, 6)], [(2, 2), (7, 1), (5, 6), (3, 7), (1, 4)], [(3, 2), (8, 4), (7, 5), (2, 8), (6, 6)]], ![[[33], [33, 258]], [[129], [18, 129]], [[12], [36], [12, 34]], [[264], [66, 264]]]⟩
def k14_0 : Cache := ![(recBits% 11 0xd2ca574a694518a2f4568a50da1742a84d08a0cb5169ad25a2b414c29652aa5146a8c516a2944a8850ea18f21e23c055cab15429a530a514929051c7a0f21e23c0660ca1923205c0b616a2b0558aa15229c3e07b0f21e0340670cc1943205d0b81682c0570ac1001f83e0780d0198320620c01782e),(recBits% 11 0x69652ba554a68c517a2d4568750da1942683d065a6b456829652aa5146a8c516a2943a853c878cf11e02b055cab15429c534a614a29251ca28f41e63c0660cb194324640b816e2d45a0ae15a2b0558aa15229c5307b0f21e0340670ca1902f05d0b61642b0550800fc1f03d06c0d0198320620bc1702d),(recBits% 11 0x69652aa534a28c517a2d45686d0ca1742684507a0d4156a2d35a4b414c29752ca354628a512a21439e43c6784f01582ac554a694c296528a494828e518a28f41e63c4660c91902dc5a8ad1562a8548a814a1f03c8780d019c330650ba1702d0590ae1582a84007c0d0198320620bc1702d),(recBits% 11 0x34b295518a2d4528750da19426845055a8b456829852aa514728d516a2944a8850c78cf11e13c0558aa95429a52ca514728c5147a0f31e43c4660cb1922e05b0b415c2b0558aa1522a0538a614a1ec3d0790d01943205e0ba1702d85a0b21602b8560aa1001f03d06c0d41a0330620c01782e)]
theorem table14_0 : correct roots z14.1 d14_0 k14_0 = true := by decide +kernel
theorem single14_0 : fast roots z14.1 z14.2 d14_0 k14_0 1 = true := by decide +kernel
def q14_0 := quick z14.1 z14.2 d14_0 k14_0 2
theorem step14_0_0 : (pairRows.take 40).all q14_0 = true := by decide +kernel
theorem step14_0_1 : ((pairRows.drop 40).take 40).all q14_0 = true := by decide +kernel
theorem step14_0_2 : (((pairRows.drop 40).drop 40).take 40).all q14_0 = true := by decide +kernel
theorem step14_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q14_0 = true := by decide +kernel
theorem double14_0 : fast roots z14.1 z14.2 d14_0 k14_0 2 = true := by
  change pairRows.all q14_0 = true
  apply joinRows 40 step14_0_0
  apply joinRows 40 step14_0_1
  apply joinRows 40 step14_0_2
  exact step14_0_3
theorem checked14_0 : check roots z14.1 z14.2 d14_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table14_0 single14_0 double14_0
theorem pass14 : certify roots z14.1 z14.2 d14_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked14_0,Bool.and_self]
  · decide +kernel
theorem ready14 : ready (base roots) (OddTwo.Small.colour z14.1) z14.2 := word lab tri pass14
def z15 : ℕ × Shade := ((recBits% 11 0x3502114218250460840b80cc89902434248450520640a810c1113212420608a11402484808a112210310510a01182282a0520a01381d), 0)
def d15_0 : Data := ⟨![[(8, 2), (1, 1), (5, 7), (0, 3), (4, 5)], [(6, 7), (3, 2), (1, 5), (8, 3), (7, 1)], [(5, 8), (7, 3), (6, 2), (8, 5), (2, 1)], [(0, 5), (3, 1), (2, 4), (6, 6), (7, 2)]], ![[[33], [48], [48, 66]], [[10], [66]], [[36], [68], [36, 66]], [[132], [9, 132], [33, 132]]]⟩
def k15_0 : Cache := ![(recBits% 11 0x34b295d2aa534628bd15a1d43686509a0f41969ad25a2b414c29752ca554a28e51aa314528950ca14f21e33c2780ac1572ac554aa14e298528a494728c514798f1198324640b716a2d0570ad1542a45287b0f41e43c0660ca1902e85c0b415c2b0550800fc1f03d0780d81a8320620bc1702d),(recBits% 11 0x34b295528a3145a8ad0ea1742a84d07a0d41569ad25a2b414ba9652aa5146a8b514a2143a863c878cf11e12b055cab15529c52ca494828e5187a0f31e43c0660ca1902e05b8b51682b8568ab1542a0538a614a1f03d87a0f01a0330650c81782e85b0b41642c0570ac1542003f07c0f01b0350620c01782d),(recBits% 11 0x69652aa534a28b515a2943a8650ba1341e835055a8b4d6929752ca514728d518a2944a8850ea14f21e33c255caa94e29a528a494828c5147a0f31e2330658ca16c2d4570ad1582ac540a714c1f03d87a0f21e0338660c81782e85c0b61682c8580ae1582a83f07c0f41e03606a0d0198320620c01782e),(recBits% 11 0x34b295528a3145e8ad14a1d4368650ba15426845065a6b4968ad052aa5146a8b514a2143a863c8784f01582aa550a714c296528a494728c3cc790f11e0330658ca1902e05b8b515c2b0558aa1522a05387c0f61e0340670ca1902f05d0b816c2d0590ae1582003f0780d81a8340640c41802f)]
theorem table15_0 : correct roots z15.1 d15_0 k15_0 = true := by decide +kernel
theorem single15_0 : fast roots z15.1 z15.2 d15_0 k15_0 1 = true := by decide +kernel
def q15_0 := quick z15.1 z15.2 d15_0 k15_0 2
theorem step15_0_0 : (pairRows.take 40).all q15_0 = true := by decide +kernel
theorem step15_0_1 : ((pairRows.drop 40).take 40).all q15_0 = true := by decide +kernel
theorem step15_0_2 : (((pairRows.drop 40).drop 40).take 40).all q15_0 = true := by decide +kernel
theorem step15_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q15_0 = true := by decide +kernel
theorem double15_0 : fast roots z15.1 z15.2 d15_0 k15_0 2 = true := by
  change pairRows.all q15_0 = true
  apply joinRows 40 step15_0_0
  apply joinRows 40 step15_0_1
  apply joinRows 40 step15_0_2
  exact step15_0_3
theorem checked15_0 : check roots z15.1 z15.2 d15_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table15_0 single15_0 double15_0
theorem pass15 : certify roots z15.1 z15.2 d15_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked15_0,Bool.and_self]
  · decide +kernel
theorem ready15 : ready (base roots) (OddTwo.Small.colour z15.1) z15.2 := word lab tri pass15
def batch : Palette := [z12, z13, z14, z15]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready12
  · exact ready13
  · exact ready14
  · exact ready15
end EFL13M33Three.QuadNine.OddFour.Cells.Y0.B12
