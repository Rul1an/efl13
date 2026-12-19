module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B40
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

def z40 : ℕ × Shade := ((recBits% 11 0x390a91c918150251122144084908a0941081ca11402244288490820c414610c1180280458851081883085008a0c41802a04c0900d01802c0540a00c), 6)
def d40_0 : Data := ⟨![[(6, 2), (3, 0), (7, 5), (8, 7), (2, 8)], [(8, 3), (7, 1), (3, 2), (5, 5), (4, 8)], [(0, 4), (6, 3), (2, 0), (7, 2), (8, 1)], [(4, 3), (1, 2), (8, 5), (6, 1), (5, 4)]], ![[[136], [68, 136]], [[40]], [[68], [257], [130, 257]], [[80], [10, 80], [34, 80]]]⟩
def k40_0 : Cache := ![(recBits% 11 0x68750ca1742a84d07a0aab15429752aa514728d516a294428650a650c99912ae558aa94e29852ca494828e5187a0f21e23c0660cb194320568ac1562a8548a814e2985287c0f61e83c0670cc1943205e0ba1702d0590b015c2b03f07c0f01b0350680c81883005a0840f81e0360680c8130240440800f),(recBits% 11 0x68750da1942e84d08a0f419562ab550a614ba96528a3946a8c510a1d42992322640ac1572ac554aa14e29a530a594a292520a394628a3c8788f0198320560ab1542a4538a60f61e43c0670cc1902e85c0b61682c0560aa1001f83d06c0d4198320620b81682204007c0f01d03806c0d0190260480880f),(recBits% 11 0xd0da1942e85508a0cab1552a9550a614aa9451ca314528950ea18ca193324640ac15729c534a614a292520a38f41e63c8788f0196328648c815c2b4560ab1542a4540a70f81ec3d0790f019c328640bc1742d85a0b215c2b04007e0f01b0350680cc1883005e0b81102103e0780e81c03404808810),(recBits% 11 0x1a1d43685509a1141a82aac556aa954aa8530a5d4b295528a3946a8c512a2143a8650a650c89562aa550a714c294524a394628a3cc790f1194324640ad1582a8540a714c1f03d87a0f21a0330650bc1742e0590b015c2003f07c0f41a8340640c41802e05a0881081e03a0700d81a03204c0880f)]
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
def z41 : ℕ × Shade := ((recBits% 11 0x390690d20817019c138170088109a0a410508a0110214424838c3144220428520a2128220320620c01482604a0640c0160280380680c), 1)
def d41_0 : Data := ⟨![[(5, 5), (0, 3), (2, 2), (7, 4), (8, 6)], [(4, 3), (8, 5), (6, 0), (2, 4), (7, 6)], [(4, 7), (5, 6), (6, 4), (3, 8), (7, 3)], [(6, 2), (8, 7), (3, 5), (1, 0), (5, 3)]], ![[[5], [33], [257]], [[20], [80], [80, 132]], [[40], [48]], [[10]]]⟩
def k41_0 : Cache := ![(recBits% 11 0x1a1b43285d0aa0f415562aa552aa14c295528a394628b512a1d42994326648c89582ae554aa14d29852ca514929051ca28f41e63c8788cc194324570ad1582ac548a80f81ec3d0790f019c328640bc1702d85a0b21602b8550800fc1e83c06c0d4198320600bc168220420780e81c0260480880f),(recBits% 11 0x68750da1942a84d07a0aaad552a9550a594aa9451aa314528850ca14ca1932b0554aa14d296528a494828c5147a0f31e43c4660ca192320570ad1582ac550a915029c530a50f81ec3c8660ca1782e05b0b21602b8560800f81e83c06c0d41a0330640c01782e05a0881001f03a06c0c8130240440800f),(recBits% 11 0x343a8650ba1542684506a0aaa954aa852ca554a28d518a2d4528850ea1942994326644ac1572aa550a714d294524a31451e83c8660c815c2b4560aa1522a0538a50f81e83c8680ce1982f05d0b61642c0570ac1001f03d06c0d0198320620bc1682104007c0f01d03806c0d01902604808810),(recBits% 11 0x68750ca1542684507a0aab155aa9550a614ba9652aa514728b514a2543a8650a650c99912b055cab15529c530a594929051ca30f31e43c4780cb192320560ab1542a0538a60f81e43c0680ce198328640bc1702d85a0b21602b8560aa1001f83c06c0cc1883005c0b41001f03c0740e01a03204c0880f)]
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
def z42 : ℕ × Shade := ((recBits% 11 0xe42c8124a05c0470288510212422841051422825008891021041c600a3114224428840c4184298490901181802a0520a01281902c0540700c), 1)
def d42_0 : Data := ⟨![[(5, 5), (8, 7), (6, 6), (2, 0), (7, 8)], [(4, 0), (3, 5), (8, 2), (7, 6), (5, 7)], [(6, 5), (4, 2), (3, 4), (5, 0), (8, 3)], [(6, 4), (2, 5), (0, 7), (8, 6), (1, 0)]], ![[[132], [34, 132]], [[24]], [], [[3], [5], [5, 130]]]⟩
def k42_0 : Cache := ![(recBits% 11 0x1a1b43285509a1141e82aab554aa554296528a354628b514a1d4328532864cc81582aa550a714d296528a414628a3d0798f21e232c650c915c2b4558a915029c5307c0f61e43c0660ca1902f05d0b816c2d0590b015c2b0550800f81e83c06c0d41a0320620c01782e05a0881001f03c0740d01902604808810),(recBits% 11 0x1a1d43685d0aa1342283505558aa95429652aa514728c516a2944a8750c64cc91912b055cab1552a8538a694c296528a494828e518a28f31e43c4658ca1902b0558aa15029c530a50f81e8340670cc1942f05d0b816c2c8580ae1582003f07c0f01a8340640c41802d0440840f81e03a06c0d0190260480880f),(recBits% 11 0x1a1b43285d0aa1141e83505556aa55429852ea594aa9451ca3545a8a512a1d4328532864cc91572ac554a714d29852ca494828e5187a0f21e0330648c815c2b0558aa14e2985287c0f61e0340670cc1902e85c0b41642c0550800fc1e83c06c0d4198320620c0168220420800f01d03806c0d01902604808810),(recBits% 11 0x68650ba1542683505558aad552a9550a614ba9451aa3145a8850ca14ca193322560ab95629a530a59492905187a0f31e43c4780cc196328648c81582ac550a91502985287c0f41e43c0680ce1983205d0b816c2d0590b01582003f07c0f01a8330640c41802e05a0841001e03a0640900f)]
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
def z43 : ℕ × Shade := ((recBits% 11 0x721640a412460540980d0160238270284d0520528644885109210414820c21823005188a110218310510a0124190310600a4140260480580a80c), 4)
def d43_0 : Data := ⟨![[(1, 8), (3, 6), (2, 1), (6, 0), (8, 3)], [(8, 0), (7, 1), (5, 3), (0, 8), (6, 2)], [(8, 8), (6, 5), (4, 1), (7, 3), (5, 0)], [(5, 1), (2, 5), (7, 7), (4, 6), (3, 2)]], ![[[6], [10], [258]], [[65], [129], [65, 136]], [[80], [80, 136]], [[12], [48], [9, 48]]]⟩
def k43_0 : Cache := ![(recBits% 11 0x686d0ca1141e83505558aa95429852ea554728d518a2d44a8850ea1942994324644ac1552a8538a614b28e518a28f41e63c8788f019832c650ae15a2b0558a915029c530a50f81ec3d0780ce1943205e0ba1702d8590ae1582a84007e0f01a8340620c01782d04407c0e81c03204c09010),(recBits% 11 0x68750da1942e84d07a0cab155aaa530a594a28e51aa314528750a648c89902ae558aa95429a530a594a28c5147a0f31e23c0660c91902b8568ab1542a4530a50f81ec3d0790f01a0338650c81742e05b0b41642b8560800fc1f03d0780d81a8330640c41782e05a0881082003e0740d81a03204c0880f),(recBits% 11 0x1a1d4368650ba1342283d06554aa55429852ca554728c516a2944a8750ca14ca1932b055cab15429c534a614a29251ca28f31e23c0658ca1922b4560aa15029c530a50f81ec3c8780d01943205e0ba16c2d0580ac1542003f07c0f41e0360680cc190310600bc1682104007c0f01d03806c0d0190260480800f),(recBits% 11 0x343a8650ba1542684506a0aaad54aa8530a5d4a28e51aa2d4528850ca14ca192322640ac1572ac550a714d296528a494828e518a28f41e232c650c915c2b4560a915029c5307a0f21e0340660c81702d85a0b215c2b05507e0f01a8340660c81802f05a0881082003c0740d81902604808810)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B40
