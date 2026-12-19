module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0x1c8148a90d2092324204c07704e011121140c814a110a212414820c218228c450850c214828850092120190310540a01201b02c0380680c), 2)
def d20_0 : Data := ⟨![[(5, 1), (7, 3), (8, 5), (4, 8), (3, 0)], [(7, 7), (1, 1), (3, 3), (8, 0), (4, 5)], [(7, 8), (5, 0), (8, 4), (6, 1), (2, 5)], [(0, 5), (6, 8), (8, 6), (5, 7), (2, 1)]], ![[[40]], [[10], [18], [130]], [[68], [68, 136], [68, 257]], [[257], [20, 257]]]⟩
def k20_0 : Cache := ![(recBits% 11 0x1a1d43685d0aa1341a82aab554aa14c29752ca5146a8c514a254428750a650c919132055cab1552a8538a694c296528a494828e5147a0f21e2328648ae15a2b0558a915029c5307a0f21e0340660ca1902f05c0b415c2b05507e0f81e83c06a0cc1903005e0b81102003e0780e81c0360680c8130240440800f),(recBits% 11 0xd0ea1942a84d07a0d415562ab552a614ba9652aa3946289510a1d43193324644c81582ac554aa14e29a530a5149290518a28f31e43c4780cc196324640ae15a2b0550a915029c530a50f61e43c0670cc1942e85a0ae1582a84007e0f41e0350640c41802d0440841001e03a0700d81a03204c09011),(recBits% 11 0x1a1d43685d0aa13422832ac556aa54ba9652aa3946a8c512a2143a86328644c81562a8538a614b294524a394628a3d0798f21e0330658ca15c2b4550a915029c5287c0f61e83c8780ce198328640bc1742e05b0b41642c0570aa0fc1f03d0780d41a0330640c41782e05a0841001f0380680c8130240440800f),(recBits% 11 0xd0ea1b42e85509a10ab155aaa552aa14ba9652aa514728d518a2d45289510a18ca193324640ab9562a8538a694a292520a38f41e23c0660ca1902b8560ab1542a4538a60f81ec3d0790f0198328640bc1742e05b0b41642c0570ac0fc1e83c06c0d41a0330600bc170210400780e01b03404c08810)]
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
def z21 : ℕ × Shade := ((recBits% 11 0x1c8148a90d2092502a04405808e09c0a214408490820928450088909210410608a0116218420510a0128238330540a41281602a0380680c), 2)
def d21_0 : Data := ⟨![[(5, 7), (8, 0), (2, 1), (3, 4), (7, 8)], [(8, 8), (7, 7), (6, 4), (4, 6), (1, 1)], [(5, 0), (7, 4), (6, 8), (8, 6), (4, 7)], [(5, 3), (3, 5), (2, 7), (6, 0), (0, 4)]], ![[[12], [40], [40, 129]], [[18]], [], [[33], [6, 33]]]⟩
def k21_0 : Cache := ![(recBits% 11 0x1a1d4368650aa1342283d05554aa55429752aa5146a8c516a294428750a650c9992322640ac1572aa550a714d29852ca5149290518a28f41e63c8788cc1922b4560ab1522a0538a60f81e83c0680ce1943205e0b816c2d0580ae1582a83d0780d81a0330640c41782e05a0881081e03a0700d01902604808810),(recBits% 11 0x34368650ba1342283d06558aad552a8530a5d4b29451aa3145289510a1d42994322640ac1572aa550a694b294520a31451e83c8788f0196328648c815a2b0558a915029c530a50f81e83c8780d0198328640b61682c8570ac1001f83e07a0d0198320620c01782e05a0841001f03c0740d81a0320480880f),(recBits% 11 0x68750ca1742a84d07a0d415562ab554aa14c29752ca514728d518a2944a8850e64cc89902b055caa95429c534a594a292520a31451e63c8788cc196328648ae15a2ac548a814e2983d87a0f219c330650c81742e05a0b01582a84007e0f41e0360680cc190310600bc1702d0440841001f03a06c0d0190240440800f),(recBits% 11 0x343a86d0ca1542283d06558aad5529852ea514728d518a2d4528750ca14ca192320560aa95429c530a594728c5147a0f31e43c4660cb1942b8568ac1562a05387c0f41e0340670ca1742e05b0b41602b8560aa1001f83c06c0d41a0320600bc1682203e0780e01a0320480800f)]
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
def z22 : ℕ × Shade := ((recBits% 11 0x721522a4124604c0880d0160222042682904205408504a0110214424838c21802845008b10c18c290510a0124230450640c4150290500940d00c), 3)
def d22_0 : Data := ⟨![[(0, 5), (3, 4), (8, 0), (6, 7), (4, 1)], [(8, 1), (5, 6), (7, 2), (6, 4), (3, 0)], [(5, 7), (8, 8), (4, 0), (7, 6), (6, 2)], [(2, 5), (8, 6), (5, 1), (1, 0), (7, 7)]], ![[[257], [24, 257], [136, 257]], [[136], [33, 136], [66, 136]], [], [[130]]]⟩
def k22_0 : Cache := ![(recBits% 11 0x343a86d0ba15426832ab554aa14c29752ca554a28e51aa3145a89510a1d43192322640ab1552a8538a614b294524a39461e63c8788cc196328640ae15a2b0558aa1522a05387b0f41e0330650c81742e05b0b41602b8560800fc1f03c06c0d0190310600bc110210400780e81c03404808810),(recBits% 11 0xd0ea1b43285d09a1141e832ab552a614ba95528a3946a8b514a254428650a650c9191320560ab15529c530a514928e518a28f41e63c8780cb194320570ad1582a8548a714a1ec3d0790f01a0338660ca1902f05d0b61682c8580ae1541f83e0780d41a0330640c01702d0440800f81e03806c0d01902604808810),(recBits% 11 0x343a86d0ca1542684507558aa954aa8530a594a28e518a2d4528950ea1942993322640ab9562aa550a614b294520a39451e83cc788cc196328648ae15a2b0548a814e2983e07b0f01a0338650ba16c2d0590ac1542003e07a0f01b0350680cc1802f05c0b41102104007c0f01d0380680c8130240440800f),(recBits% 11 0x1a1d43285508a0f41555aa9550a5d4b295518a2d4428750ca14ca193324644c81582ae554a714c294524a414728c5147a0f31e2330658c91902b8558aa1522a0530a50f81ec3d0790f019c330650bc1702d85a0b21602b8550800fc1f0340660c81883005e0b81682204007c0e81b03404c0800f)]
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
def z23 : ℕ × Shade := ((recBits% 11 0xe41a472420540981101a0238270284d052042224408510820c414820c2180288508a0112218308600a4128248470640c01402604a0540680c), 5)
def d23_0 : Data := ⟨![[(4, 7), (5, 8), (8, 0), (7, 3), (6, 2)], [(7, 7), (6, 4), (8, 6), (0, 0), (5, 3)], [(8, 4), (6, 1), (2, 7), (3, 2), (1, 8)], [(8, 3), (5, 0), (4, 1), (2, 6), (3, 4)]], ![[[80], [80, 132]], [[33], [65], [33, 258]], [[10], [258], [10, 20]], [[20], [24], [6, 24]]]⟩
def k23_0 : Cache := ![(recBits% 11 0x343a86d0ba1342283505558aa55429852ca514728c516a2944a8750ca14c99912ac554aa14d29852ca514828e5187a0f31e4330658ca15a2b0550a915029c5287c0f41e4340670cc1942f05d0b816c2c8580ae1001f83e07a0f01b0350680cc190310600bc1702d0440840f81e03806c0d0190260440800f),(recBits% 11 0x1a1d43685d09a0d415562aa552a614ba9652aa3946a8c512a1d43194324640ab9562a8538a694c294524a38f31e43c4780cb194324568ac1562a8538a50f61e83c8780d019c330640bc1742d85a0b215c2b0550800fc1f03d0780d81a8340660c81882e05a0881001f03c0740d81a0320440800f),(recBits% 11 0x686d0ba1342283d06558aa954aa852ea554a28d518a2d44a8850ea14ca193324640ac1572a8534a614a292520a28f41e63c8788f0198324640ac1562a8548a814e2983e07a0f21e0340670ca1742e05b0b41602b8560aa1001e83c0680c81882f05c0b41081f03c0740d0190240440800f),(recBits% 11 0x343a86d0ca1742684507a0caad552a8530a594aa9451aa3145a8a512a214328532864cc81582ac554a714d29852ca514929051ca31451e83cc780cb194320570ad1582a8540a714a1ec3c8650c81782d85a0b21602b05507c0f41e0350660c81782e05a0881001e03a06c0d01902604808810)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B20
