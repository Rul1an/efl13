module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6.B24
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [131, 304, 328, 388]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z24 : ℕ × Shade := ((recBits% 11 0x708e10a453060540981101180282502a012124141e608c01432244448810920a4105009211422430860094118228440620a81402604a0600b014), 1)
def d24_0 : Data := ⟨![[(7, 2), (8, 5), (5, 8), (6, 0), (2, 6)], [(4, 5), (7, 4), (0, 2), (8, 8), (3, 7)], [(7, 5), (6, 6), (1, 3), (8, 0), (2, 8)], [(0, 4), (3, 8), (8, 6), (1, 0), (5, 3)]], ![[[96], [12, 96], [96, 144]], [[17]], [], [[9], [33], [34]]]⟩
def k24_0 : Cache := ![(recBits% 11 0x1a1d4368650aa1342283d05788f09e0b24646c8569ad25a2ab1552a93c8780ca191320558aa95429c530a594928e518a28cc196324640b716a2d0568ab1542a4530a50f81ec3d0790f0198328640bc1742e05b0b41642c0570ac1541f83e07a0d81a8340640c01782e05a0841001f03c0700d819),(recBits% 11 0x1a1942e85509a0d415e23c3784f0191b22640b5169ad2556aa9541e43c6788f0994324644ab9562aa550a714d296528a494828c514658ca1923205c0b716c2d0570ad1582ac550a91502985287b0f41e4340670cc1942f05d0b81602b03f07a0f01a8340660c01702d0440841001f03c0740e01a),(recBits% 11 0x1a1d42e85509a0f41a82bc4786f0992323644c856a2d35a4ab1552a93c878cf1193324640ab9562a8538a694a292520a28cc196328648c816e2d85a8b415c2b4550a914e2985287c0f61e43c0660ca1902f05d0b61682c8580ae1582a83f07c0f41e03606a0cc1883005e0b41081f03c0700d81a),(recBits% 11 0x343a85d0aa13422833c4786f09e0bc0646c8990b205a8b4d68ad0558aa9541e33c4784f0194326648c81582ae558aa95429c530a594a29051ca30cb1943205b8b616a2ac550a714c1ec3d0780d0198328640bc1702d8590b015c2b04007e0f81e0360680c8188300440800f81e03a0700d81a)]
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
def z25 : ℕ × Shade := ((recBits% 11 0x708522a434826140a81301d40a8048490510a0e41860ca091221242082092122220428620c0148288500961142203305409812819), 2)
def d25_0 : Data := ⟨![[(3, 1), (2, 5), (8, 3), (7, 7), (6, 6)], [(1, 0), (7, 4), (2, 3), (0, 7), (5, 5)], [(7, 8), (8, 5), (4, 0), (1, 7), (3, 3)], [(4, 1), (5, 7), (8, 0), (0, 4), (6, 5)]], ![[], [[5], [160], [5, 160]], [[18], [24]], [[65], [40, 65]]]⟩
def k25_0 : Cache := ![(recBits% 11 0xd0da1742a84d08a0d415e13c1780c9190b205a4b45682ac554aa4f19e23c2780c9992322640ab9562a8534a594a29051ca30cc196328648b716c2d0570ad1582ac548a814e2985287c0f61e8340660c81782e85c0b61682c8580ac1542003f07c0d81a8340660c01782e0440841001e03a0700d819),(recBits% 11 0x68750da1942e84d07a0d415e23c3784c8d902d45a6b49682ac556aa9541e33c4784f0194326648c89902b055caa14e29a52ca494728c514658ca1922dc5a8b415a2b0558a714c2943d87a0f21e0340650c81782e85c0b61642b0550800fc1e83c06c0d41a03105e0b81682204207c0e81a),(recBits% 11 0x1a1d43285509a1141de23c3782c8d913215a8b4d68aab554aa4f21e33c4784ca193322640ac1572ac554aa14c296528a494828e518a28cb1923205c0b716c2d45a0ae1582ac550a915029c530a50f61e0340650c81782d8580ac1541f83e07a0d0198320600bc1702d0440800f81e03a0700d019),(recBits% 11 0xd0ea1b42e85509a0d415e1bc1780c9191b22640b5169ad25a2ab155aaa552aa0f19e23c064cc91912ac554aa14d29852ca514728c330658c81702dc5b0b415c2b4560a914e2943d87a0f21a0338660bc1742e05b0b215c2b04007e0f81e83c06c0d0198320620bc1702d0440841001f03c0740d019)]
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
def z26 : ℕ × Shade := ((recBits% 11 0xe12c2148661c0a81302181a82502a012020e304508a091021242083104144280448840c41843005108a110188300560981281a0320580a814), 0)
def d26_0 : Data := ⟨![[(5, 3), (7, 2), (6, 7), (8, 6), (3, 4)], [(1, 1), (8, 3), (5, 6), (2, 4), (4, 5)], [(8, 4), (0, 8), (1, 5), (3, 1), (7, 3)], [(7, 6), (0, 2), (2, 8), (8, 1), (4, 4)]], ![[[96], [160], [9, 160]], [[6], [6, 17]], [[10]], [[20], [144], [5, 144]]]⟩
def k26_0 : Cache := ![(recBits% 11 0x343a85d0aa1341e83505788f0de0324646b5169ad25a0aad552a83c6784ca191320560ab9552a8538a694b292520a3145196328648b816e2d85a8ae15a2b0548a814e2983d8790f01a0338660c81782e85c0b61682c8580ae1581f83e07a0d41a0330640bc1702d0440800f81e03a0700d019),(recBits% 11 0x68750da1942684507a0af11e1bc2782f0192323642c8169ad25a2ab155aaa552aa0f21e13c064cc89902b0558aa94e29a530a414728c514658c91902e05a8b415c2b4558a91502983d87a0f21e0330650c81742e05b0b015c2a84007c0f01b0350680cc1883005c0b41101f03a06c0d019),(recBits% 11 0xd0ea1b42e84d08a0ef0de13c0646c8990b205a4b45682aa552aa0f21e33c4784ca193324644c81582ac554aa14d296528a494828a330648c81702dc5b0b51682b8568ab1542a4538a50f81e83c8780d019c330650c81782e85b0b41602b85507c0f41e0360640c41782d0440840f81e03a0700d819),(recBits% 11 0xd0ea1942e85509a0f415e23c3782c9191b22642b4968aac556aa9549e33c4784f0193324644ac1552a8538a694c296528a494828e514660cb194324640b816e2d45a0ae15a2b0550a914e2943d87a0f21e0338640ba1702d85a0b015c2a84007e0f41e03606a0cc190310600bc1102103e0740e019)]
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
def z27 : ℕ × Shade := ((recBits% 11 0x384b085219853060530048288910a2041a830c19422244448810a212418820a1140240450891102182984808c114220320560900b015), 0)
def d27_0 : Data := ⟨![[(4, 3), (1, 5), (0, 2), (8, 7), (3, 6)], [(5, 2), (8, 3), (4, 5), (0, 8), (7, 4)], [(6, 3), (2, 2), (7, 8), (8, 1), (3, 5)], [(8, 8), (1, 2), (2, 3), (7, 6), (5, 5)]], ![[[17], [10, 17], [17, 66]], [[33], [144]], [[192], [12, 192]], []]⟩
def k27_0 : Cache := ![(recBits% 11 0xd0ea1942a84d06a0af11e1bc2782f0192323644c85902d45a6b45552a9550790f19e23c2780ca193324644ac1562aa550a694c294524a4145196328648b816e2d85a8b415c2b0550a91502985287b0f41e4340670cc1942f05d0b81642b03f07c0f41e0350680c81802e05a0881082003c0700d019),(recBits% 11 0x686d0ca1542683d05786f09e0bc0646c8990ad35a2aad552a9550790f11e1326644c81582ae558aa95429c534a614b294524a314519832c650b816e2d85a8ae15a2b0558a714c1f03d8790f01a0328640bc1742d85a0b21582a83f07c0f41e0360680cc1903105e0b8168220420800f81e03a06c0d019),(recBits% 11 0x68750ca1742a84d07a0d415e23c1648c8d90b205a8b4d682ab552aa0f21e33c2650c9992322560ab95629c534a614b29051ca30cb1943245c0b61682b8568ac1562a8548a814e2985287b0f41e43c0680ce1902f05c0b61682c8580ae1582a83f07c0f01a8330640bc1702d0440841001e03a0700d819),(recBits% 11 0x1a1d43686509a1141e833c4784f05e0322642c816a2d25a0ab1552a955078cf11e132864cc9191320560ab9552a8538a614a29051ca3145196324640b716a2d0568ac1542a0538a614a1f03d87a0f21e0340670ca1782e85c0b41642c0570ac1542003f07a0f01b0350680c41802f05c0b41102103c0740d019)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y6.B24
