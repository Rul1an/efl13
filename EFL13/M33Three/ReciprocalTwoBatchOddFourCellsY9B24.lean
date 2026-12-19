module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y9.B24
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

def z24 : ℕ × Shade := ((recBits% 11 0x390b20522a4324604c08702e011120a41282102112222440851071843045188610a210308600a0124230320600a01281b02a0500700d), 3)
def d24_0 : Data := ⟨![[(2, 4), (8, 7), (6, 5), (5, 1), (7, 6)], [(8, 1), (6, 2), (5, 5), (7, 8), (3, 7)], [(8, 8), (3, 0), (4, 7), (6, 1), (1, 5)], [(7, 2), (8, 4), (0, 5), (4, 8), (2, 6)]], ![[[68], [48, 68], [68, 129]], [[40]], [[10], [80], [6, 80]], [[17], [17, 132]]]⟩
def k24_0 : Cache := ![(recBits% 11 0x1a1d4368650aa1342283d05556aa954a9752ca5546a8c514a1d4328532864cc89902b055ca714d296524a414628a3c8788f0198328648c815c2b0558aa15229c5287c0f61e83c8780d01983285e0ba1702d85a0b21602b8560800fc1e8360680cc190310600bc1702d0440841001f03a0700d81a0240440800f),(recBits% 11 0x1a1d4368650ba1342283d06554aa55429852ca554a28c516a2944a8750c650c999232055cab15429c534a614a29251ca28f41e63c4780c91902b8568ab1542a0530a50f61e83c8780d019c330650bc1742e05a0b21602b8560aa0fc1e83c06a0d01983005e0b41102003e0780e81c0360680c8130240440800f),(recBits% 11 0x1a1b43285d09a1141d562ab554aa14c29752ca5146a8b514a2543a8650a650c81582aa550a614b294524a39461e83cc788f019832c650ad1582a8548a814c2943e07b0f01a0328640ba16c2d0590b01582a83f07c0f01a0320620c01782d0420800f81d03806c0d0190240440800f),(recBits% 11 0x343a86d0ca1542684505558aad5529752ca554728d518a2d44a8850c650c919132055cab1552a8538a694c294524a31451e43c4780cc194324640ae15a2b0558aa1522a0530a50f81e83c8780cc1943205e0b816c2c85507e0f41e03606a0d0198320620c01702003e0780e01a0320480800f)]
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
def z25 : ℕ × Shade := ((recBits% 11 0xe42c839024949181302202b8170088910a124128190214122444085104180288508a011621831053094120230450620a0138150280380680c), 2)
def d25_0 : Data := ⟨![[(6, 7), (4, 3), (7, 8), (0, 0), (8, 5)], [(8, 4), (2, 7), (3, 5), (7, 1), (4, 0)], [(8, 1), (3, 3), (5, 0), (1, 6), (6, 8)], [(7, 0), (6, 6), (2, 1), (5, 5), (8, 8)]], ![[[129]], [[24], [132], [18, 132]], [[10], [34], [258]], [[68]]]⟩
def k25_0 : Cache := ![(recBits% 11 0xd0da1942a83d06a0aab155aa9550a614ba95528a3946a8b514a1942994326648ab9562aa538a694c296524a39461e83cc790f019832c650c915c2b4558aa15229c530a50f81ec3d0780d019c3205d0b81682c8570aa1001f83e07a0f01b0350680cc1903105c0b41102003e0780e81b03204c08810),(recBits% 11 0x343a86d0ca1742684507a0cab154aa8530a594728c516a2944a8650a64cc9191320560ab95429c534a614b29251ca31451e43c4780cc196320570ad1582ac550a915029c5307b0f219c330640ba16c2d0580ae1582a84007e0f01b0330640c41802e05a0841001e03a0700d8190260480880f),(recBits% 11 0xd0ea1942684507a0cab1552a8530a5d4b295528a394628b514a254428750ca14c9992322640ab9562aa550a614b294520a39461e83cc788cc196320558aa1522a0530a50f81ec3d0780ce198328640bc1702d85a0b215c2b0550800fc1f03c06c0d01802f05a0880f81e03a0700d8190260440800f),(recBits% 11 0x1a1b43285d0aa1141e83505558aad5529852ea554728d518a2d44a8750c650c9992320560aa14e29a530a51492905147a0f11e0330650c91902b0558aa15229c530a50f81ec3d0790f019c328640bc1702d85a0b21602b8550800fc1e83c06c0d4198320600bc1702d0440840f81d0380680c8130240440800f)]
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
def z26 : ℕ × Shade := ((recBits% 11 0x1c814869049292302a04c0880ae09c0b8044284d0520640850c89110212304600a2114220438620c0144230450880ac130250320600b00c), 2)
def d26_0 : Data := ⟨![[(7, 6), (3, 1), (0, 3), (5, 0), (8, 4)], [(4, 4), (8, 0), (2, 1), (3, 7), (6, 6)], [(7, 0), (6, 1), (8, 5), (4, 6), (2, 7)], [(7, 3), (1, 6), (8, 8), (6, 4), (5, 1)]], ![[[9], [40], [40, 129]], [[12], [12, 80]], [[68], [18, 68]], [[130], [33, 130]]]⟩
def k26_0 : Cache := ![(recBits% 11 0x686d0ca1742a84506a0aab155aaa530a5d4b29551aa3145a89510a18ca193324644c81582ae558aa95429c534a614b294524a31451e83c4780ca1902b8560ab1542a4530a50f81ec3d0780d019c330650c81782e05b0b41642c0560aa1001f03c06c0d41a0320620c01102103e0780e01a03204c0900f),(recBits% 11 0x68750ca1542684507a0aab1552a9550a614ba95528a3946a8c516a254428750ca14c999232255caa95429a530a594a29051ca28f41e63c8788cc194324570ad1582ac550a915029c530a50f81e83c8680ce1942f05d0b81642b8560800f01b0340660c81782e05a0881081f03c0740e01a0260480800f),(recBits% 11 0x343685d0aa1342283505558aad552a952ea594aa8e51aa3145a89510a18ca19232055caa14e29a530a514929051c7a0f21e23c0660cb194324640ae15a2ac550a915029c530a50f81e43c0660ca1902f05c0b615c2b05507e0f81e83606a0d0198320620bc1702d0420800f81e03806c0d0190260480880f),(recBits% 11 0x343a86d0aa1342283505558aad552a9530a5d4aa8e518a254428750c650c89902b0558aa95429c530a514928e518a28f31e43c4650c91902b4560aa1502985287c0f61e83c8780d019c330650c81782e85c0b41642c0570ac1542003f07c0f41e03606a0c81883005e0b4110210400740d81a0320480880f)]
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
def z27 : ℕ × Shade := ((recBits% 11 0x720521a4124e05409811019c138144488510211420825039422244448810b1843046008a10c210308520a0114220320540a0130250340640a80c), 4)
def d27_0 : Data := ⟨![[(6, 5), (3, 1), (8, 2), (5, 3), (4, 6)], [(5, 1), (4, 8), (2, 0), (8, 6), (6, 2)], [(7, 0), (1, 3), (6, 1), (8, 5), (5, 2)], [(2, 1), (8, 0), (0, 7), (7, 5), (3, 8)]], ![[[24], [24, 33]], [], [[130]], [[129], [136]]]⟩
def k27_0 : Cache := ![(recBits% 11 0x343a86d0ba1542684506a0aab155aaa550a614b295528a3946a8b514a254428750ca14c9992322560ab9562aa538a694c296524a414728c3c8788f0198328640ae1582ac550a914e2983d8780ce1983285d0b816c2d0570ac1542003f07c0f01b0350680c01782d0420800f81e03a0700d0190260480880f),(recBits% 11 0x343a8650ba1542683d06a0aab155aaa552aa14c29752aa5146a8c516a2944a8850ea14c999232055caa95429a530a514828c5147a0f31e4330658c915c2b4560ab1522a0538a60f61e83c0680ce1902f05d0b41642c0570aa1001f83d0780d81a8340660c81882f05c0b41101f03c0700d01902604808810),(recBits% 11 0x68750ca1542683d06a0aab155aaa552a614ba9651aa3144a8850ea18ca193322640ac1572aa550a714d294524a41461e63c8788f0196328648ad1582a8538a614a1ec3d0790f01a0330650c81782e85c0b21602b8550800fc1f03d0780d81a0320620c01782e05a0881082003c0700d81a03204c0900f),(recBits% 11 0xd0ea1b42a84d08a0aaa55429852ca554728c516a294328532864cc9191320560ab95529a530a594a292520a28f41e63c4780cb194320570ad1582ac550a914c2943d87a0f21e0340660ca1782e85c0b41642c0560aa0fc1f03d0680cc1903005c0b41102104007c0e81c03404c09010)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y9.B24
