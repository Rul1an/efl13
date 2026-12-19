module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y0.B0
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

def z0 : ℕ × Shade := ((recBits% 11 0x1d0750aa042284302a04c08808c81212414228410491222242484105182284500921222404508810c2143105308a1101882b04c0941201e), 0)
def d0_0 : Data := ⟨![[(8, 3), (7, 5), (6, 7), (2, 1), (5, 4)], [(1, 1), (7, 4), (0, 8), (4, 7), (2, 5)], [(1, 6), (5, 1), (3, 5), (6, 4), (8, 2)], [(7, 7), (6, 8), (4, 1), (0, 5), (8, 4)]], ![[[36], [132]], [[20], [20, 130]], [[34], [264], [34, 65]], [[257]]]⟩
def k0_0 : Cache := ![(recBits% 11 0x69652ba554a68c516a2b43a86d0ba1341e832d45a6b496829852ca3946a8c514a254428750a78cf09e02b0554aa14e29a52ca494828c514798f21e23c0658ca1922d45a0ad1582a8540a714c2943d87a0f21e0340660ca1902f05d0b816c2d0590b015c2b04007c0f41e03606a0d0198320620c01702d),(recBits% 11 0x1a594ae95529a5145e8b515a2943a8650ba13422832d45a4b414ba96528a3946a8c512a21429e43c6788f09e02ae558aa95429c534a614b292520a31451e83c8788f019832c650c91902d85a8b415a2b0558a91502985287c0f41e0328640bc1702d8590ac1541f83e07a0f01b0350660c41702d),(recBits% 11 0x34ae94d17a2d4568a50da1942e84507a0ab5169ad25a2a614ba9652aa5146a8c516a254428750ca14f21e23c0560ab15529c530a594728c514798f21e0330658c81702dc5b0b415c2b4548a814e1f03c8780d019c330650c81782e85c0b61642c0570ac1541f83d0780d81a8330620c01702d),(recBits% 11 0x1a574aa94d28a2f45a8ad14a1b43285d06a0ab5169ad1530a5d4b29551ca354628b512a1d431e43c6788f01582ae558aa14e29a530a514928e5147a0f31e23c0660cb194324640b816e2d85a8ae1582ac550a914e2985287b0f21e0340670c81782e85b0b41642b0550800fc1f03d0780d81a8340640c41782e)]
theorem table0_0 : correct roots z0.1 d0_0 k0_0 = true := by decide +kernel
theorem single0_0 : fast roots z0.1 z0.2 d0_0 k0_0 1 = true := by decide +kernel
def q0_0 := quick z0.1 z0.2 d0_0 k0_0 2
theorem step0_0_0 : (pairRows.take 40).all q0_0 = true := by decide +kernel
theorem step0_0_1 : ((pairRows.drop 40).take 40).all q0_0 = true := by decide +kernel
theorem step0_0_2 : (((pairRows.drop 40).drop 40).take 40).all q0_0 = true := by decide +kernel
theorem step0_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q0_0 = true := by decide +kernel
theorem double0_0 : fast roots z0.1 z0.2 d0_0 k0_0 2 = true := by
  change pairRows.all q0_0 = true
  apply joinRows 40 step0_0_0
  apply joinRows 40 step0_0_1
  apply joinRows 40 step0_0_2
  exact step0_0_3
theorem checked0_0 : check roots z0.1 z0.2 d0_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table0_0 single0_0 double0_0
theorem pass0 : certify roots z0.1 z0.2 d0_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked0_0,Bool.and_self]
  · decide +kernel
theorem ready0 : ready (base roots) (OddTwo.Small.colour z0.1) z0.2 := word lab tri pass0
def z1 : ℕ × Shade := ((recBits% 11 0x741681a8104a08c10813016023214868450820a3026008990a21242083105184300510a1140244440870c21802904608a110190310560980f01c), 3)
def d1_0 : Data := ⟨![[(3, 5), (6, 0), (7, 7), (8, 4), (2, 1)], [(2, 0), (4, 2), (0, 1), (1, 6), (8, 5)], [(6, 5), (7, 1), (4, 6), (5, 4), (8, 8)], [(0, 2), (7, 5), (6, 4), (3, 1), (5, 0)]], ![[[260], [264]], [[18], [258], [129, 258]], [[48], [144]], [[9], [129], [9, 48]]]⟩
def k1_0 : Cache := ![(recBits% 11 0x1a594aa8ad14a1d43285d0aa1341e835055a8b4d68ad052ea554a28e516a2944a8850a790f19e23c055cab15429c534a514929051ca28f41e63c8788cc1963245b8b616a2d0568ac1562a8548a814e2985287c0f61e83c8660ca1902f05d0b81682c8580ac1541f83e07a0d81a8340660c41782e),(recBits% 11 0x34ae95529a2f45a8ad0ca15422835055a8b4d692d0530a5d4b29551ca3145a8a512a21431e43c6788f09e02b055cab15529c530a594a292518a28f31e43c0660cb194324640b816e2d8570ab1542a4540a614a1f03d87a0f01a0338660bc1702c8580aa1001f03d06c0d0198320620c01702d),(recBits% 11 0xd2ba554a694517a2d4568a50da1942e85508a0f41a82ad35a0a614ba96528a394628a512a2143a853c8788f09572ac554a714d29852ca494828c3d0788cc194324640b816c2d45a0ae1582a8538a614a1f03d8790f01a0328640bc1742d85a0b21602b0550800fc1e83c06a0d0198320620bc1702d),(recBits% 11 0x1a554a694518a2f45a8ad14a1d4368650ba1342283d065a8b4d692d0530a5d4b29451ca354528850e78cf09e02b055caa95429c534a594a292520a30f31e43c0650c91902dc5b0b51582ac550a814e2983e07a0f21e0340670ca1902e85c0b61682c8580ae1582003e07a0f01b0340660c81882e)]
theorem table1_0 : correct roots z1.1 d1_0 k1_0 = true := by decide +kernel
theorem single1_0 : fast roots z1.1 z1.2 d1_0 k1_0 1 = true := by decide +kernel
def q1_0 := quick z1.1 z1.2 d1_0 k1_0 2
theorem step1_0_0 : (pairRows.take 40).all q1_0 = true := by decide +kernel
theorem step1_0_1 : ((pairRows.drop 40).take 40).all q1_0 = true := by decide +kernel
theorem step1_0_2 : (((pairRows.drop 40).drop 40).take 40).all q1_0 = true := by decide +kernel
theorem step1_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q1_0 = true := by decide +kernel
theorem double1_0 : fast roots z1.1 z1.2 d1_0 k1_0 2 = true := by
  change pairRows.all q1_0 = true
  apply joinRows 40 step1_0_0
  apply joinRows 40 step1_0_1
  apply joinRows 40 step1_0_2
  exact step1_0_3
theorem checked1_0 : check roots z1.1 z1.2 d1_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table1_0 single1_0 double1_0
theorem pass1 : certify roots z1.1 z1.2 d1_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked1_0,Bool.and_self]
  · decide +kernel
theorem ready1 : ready (base roots) (OddTwo.Small.colour z1.1) z1.2 := word lab tri pass1
def z2 : ℕ × Shade := ((recBits% 11 0x740d41a8108a10c208150220232264290d08a1040c810c1180226424831052083084909112022c428840c214025049090118228320600a01381e), 5)
def d2_0 : Data := ⟨![[(2, 6), (4, 0), (6, 1), (7, 4), (0, 2)], [(6, 4), (1, 3), (5, 6), (8, 8), (7, 1)], [(2, 2), (7, 7), (8, 6), (0, 0), (3, 4)], [(5, 1), (6, 0), (3, 3), (1, 6), (8, 4)]], ![[[17], [20]], [[34]], [[260], [264]], [[10], [40], [10, 260]]]⟩
def k2_0 : Cache := ![(recBits% 11 0x1a594ae95529a514628bd16a1d4368650ba15422835055a8b496829852ca554728c514a1d432853c878cf09e02b055caa94d296528a414628a3d0790f019832c650c81702dc5b0b515c2b4560ab1542a0538a614a1ec3d0780d019c2f05d0b81682c0570800fc1f03d06c0d4198320600bc1702d),(recBits% 11 0xd2ca554a694518a2d4568a50ea1942a83d06a0ab4968ad052ea594a28d518a294428750ca14f21e33c2560ab15529c534a614929051ca30f41e63c4660cb1923205c0b716a2d0570aa1522a05287c0f61e83c8780ce198328640bc1742e05a0b21602b0550800fc1f03d0780d41a0320620bc1702d),(recBits% 11 0x34ae94518a2b43a86d0ba15426835055a8b4d692d0530a5d4b28e518a2944a8750a790f19e23c2780ac1572ac554a714d29852ca494728a3cc790f11e0328648c81702dc5b0ae15a2b0558aa15229c530a50f61e83c8680ce1983285e0ba1702d0590ac1541f83e07a0d41a0330640bc1702d),(recBits% 11 0x1a574a694517a2d4528650ba1542283d065a8b4d692d15a0a614ba95528a394628a512a2143a8650a790f19e22b055cab15429c530a514929051ca28f31e43c4660cb1702dc5b0b515c2b0558a91502983e07b0f21e0340670cc1942f05c0b61682c8570ac1542003f07a0f01b0330620c01702d)]
theorem table2_0 : correct roots z2.1 d2_0 k2_0 = true := by decide +kernel
theorem single2_0 : fast roots z2.1 z2.2 d2_0 k2_0 1 = true := by decide +kernel
def q2_0 := quick z2.1 z2.2 d2_0 k2_0 2
theorem step2_0_0 : (pairRows.take 40).all q2_0 = true := by decide +kernel
theorem step2_0_1 : ((pairRows.drop 40).take 40).all q2_0 = true := by decide +kernel
theorem step2_0_2 : (((pairRows.drop 40).drop 40).take 40).all q2_0 = true := by decide +kernel
theorem step2_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q2_0 = true := by decide +kernel
theorem double2_0 : fast roots z2.1 z2.2 d2_0 k2_0 2 = true := by
  change pairRows.all q2_0 = true
  apply joinRows 40 step2_0_0
  apply joinRows 40 step2_0_1
  apply joinRows 40 step2_0_2
  exact step2_0_3
theorem checked2_0 : check roots z2.1 z2.2 d2_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table2_0 single2_0 double2_0
theorem pass2 : certify roots z2.1 z2.2 d2_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked2_0,Bool.and_self]
  · decide +kernel
theorem ready2 : ready (base roots) (OddTwo.Small.colour z2.1) z2.2 := word lab tri pass2
def z3 : ℕ × Shade := ((recBits% 11 0x1d05a0740542a83086094108170119124342282904a064086048911122041c610c0146248488880c2180248460600a81402604a0900e81c), 2)
def d3_0 : Data := ⟨![[(6, 3), (5, 4), (4, 1), (1, 7), (3, 6)], [(0, 6), (8, 4), (7, 3), (3, 0), (2, 8)], [(7, 0), (6, 1), (1, 4), (8, 3), (4, 7)], [(8, 0), (6, 5), (7, 1), (2, 4), (5, 3)]], ![[[24], [34], [24, 34]], [], [[66], [24, 66]], [[260], [34, 260]]]⟩
def k3_0 : Cache := ![(recBits% 11 0x34ae95529a514628bd16a2b4528750ca1742a84d08a0d4156a2d35a2b414c29752ca554a28c516a2944a8850ea19429e43c6788ac1562aa538a614b292520a39461e83cc780cb1943205b8b61682b8550a915029c5287b0f21a0338650c81782d85a0b21602a83f07a0f01a0330640bc1702d),(recBits% 11 0x34b295528a2f45a8a50da1942a84d08a0eb4d68ad052ea554a28e51aa2d44a8850c790f19e23c2780ab9562aa550a714c296528a414728c3d0798f21e23c0650c91902dc5b0b515c2b4560ab1542a4538a60f81e43c0660ca1902f05d0b816c2d0590b015c1f03d0780d81a0330640c41782e),(recBits% 11 0x69652aa534a28c516a2b4528750ba1542683d055a6b4968a9852ea594aa8e51aa2d44a8850ea18f21e33c4780ab9562a8538a694929051ca28f31e43c4780cc196328648c81702dc5b0b51682b8568aa1522a0538a60f41e43c0670cc1942e85b0b41602b0550800fc1f03c06c0d4198320600bc1702d),(recBits% 11 0x1a594ae95529a3145a8750da1942e84d08a0cb5169ad15a0a614aa9451ca3545a8a512a21429e33c4780ac1562a8538a694c292520a39451e63c8780cb194324640b616a2d0568ab1542a0538a60f61e83c8780d01983285e0ba1702d85a0b215c2b0550800f41e03606a0d0190310600bc1702d)]
theorem table3_0 : correct roots z3.1 d3_0 k3_0 = true := by decide +kernel
theorem single3_0 : fast roots z3.1 z3.2 d3_0 k3_0 1 = true := by decide +kernel
def q3_0 := quick z3.1 z3.2 d3_0 k3_0 2
theorem step3_0_0 : (pairRows.take 40).all q3_0 = true := by decide +kernel
theorem step3_0_1 : ((pairRows.drop 40).take 40).all q3_0 = true := by decide +kernel
theorem step3_0_2 : (((pairRows.drop 40).drop 40).take 40).all q3_0 = true := by decide +kernel
theorem step3_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q3_0 = true := by decide +kernel
theorem double3_0 : fast roots z3.1 z3.2 d3_0 k3_0 2 = true := by
  change pairRows.all q3_0 = true
  apply joinRows 40 step3_0_0
  apply joinRows 40 step3_0_1
  apply joinRows 40 step3_0_2
  exact step3_0_3
theorem checked3_0 : check roots z3.1 z3.2 d3_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table3_0 single3_0 double3_0
theorem pass3 : certify roots z3.1 z3.2 d3_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked3_0,Bool.and_self]
  · decide +kernel
theorem ready3 : ready (base roots) (OddTwo.Small.colour z3.1) z3.2 := word lab tri pass3
def batch : Palette := [z0, z1, z2, z3]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
end EFL13M33Three.QuadNine.OddFour.Cells.Y0.B0
