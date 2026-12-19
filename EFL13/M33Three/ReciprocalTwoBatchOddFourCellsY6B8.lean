module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6.B8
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

def z8 : ℕ × Shade := ((recBits% 11 0x1c2348a90d2098530605c06808c01412414808891098230044c8510520828c4808a112220428620a4140240470620c0150280480680c816), 1)
def d8_0 : Data := ⟨![[(3, 0), (4, 2), (0, 6), (8, 3), (7, 7)], [(2, 7), (3, 2), (6, 6), (5, 3), (8, 0)], [(8, 4), (7, 5), (5, 0), (4, 7), (1, 2)], [(7, 8), (1, 3), (2, 0), (0, 7), (6, 2)]], ![[[136], [144]], [[12], [12, 80]], [[34], [160], [34, 257]], [[65], [68], [34, 68]]]⟩
def k8_0 : Cache := ![(recBits% 11 0x1a1d43285d0aa1341a82bc3784f05e0323644c85902d25a0aad549e43c6788f09e032864cc91582ae558aa95429c534a614b294524a314519832c650c91702dc5b0b51682b4560ab1542a4540a50f81ec3d0680ce1983205e0ba1702d0590b01542003e07a0d81a8340660c41802e0440840f81e03a0700d019),(recBits% 11 0x686d0ca1742a84507a0d415e23c3782f0192322642c816a2d25a2b41562ab550790f09e0326644c81582ae554a714d296528a494628a330650c81702d85a8ae1582ac548a714a1f03d87a0f01a0338660ca1782e85c0b61682c8580ae1582a84007c0d81a8340640c41802f05a0881081f03a0700d81a),(recBits% 11 0xd0da1942e84d08a0ef11e1bc2780c9191ad45a4b41562ab554aa0f21e33c0650c89902b055cab1552a8534a614b292520a394628a330658c91902e05b8b51682ac550a814c2943e07a0f21a0330640b816c2d0590ae1582a84007e0f81e83c06a0d0190310600bc1702d0420800f81e03a0700d81a),(recBits% 11 0x68750da1942683d06a0af0de13c1648c8d913215a8b4d692ac556aa9549e33c4784f0193322640ab95529a530a514728a330658ca1922e05b8b51682b8560aa14e2985287c0f61e83c8780d019c328640bc1742e05a0b215c2b04007e0f01b0350680c81882f05c0b41102103c0740d019)]
theorem table8_0 : correct roots z8.1 d8_0 k8_0 = true := by decide +kernel
theorem single8_0 : fast roots z8.1 z8.2 d8_0 k8_0 1 = true := by decide +kernel
def q8_0 := quick z8.1 z8.2 d8_0 k8_0 2
theorem step8_0_0 : (pairRows.take 40).all q8_0 = true := by decide +kernel
theorem step8_0_1 : ((pairRows.drop 40).take 40).all q8_0 = true := by decide +kernel
theorem step8_0_2 : (((pairRows.drop 40).drop 40).take 40).all q8_0 = true := by decide +kernel
theorem step8_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q8_0 = true := by decide +kernel
theorem double8_0 : fast roots z8.1 z8.2 d8_0 k8_0 2 = true := by
  change pairRows.all q8_0 = true
  apply joinRows 40 step8_0_0
  apply joinRows 40 step8_0_1
  apply joinRows 40 step8_0_2
  exact step8_0_3
theorem checked8_0 : check roots z8.1 z8.2 d8_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table8_0 single8_0 double8_0
theorem pass8 : certify roots z8.1 z8.2 d8_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked8_0,Bool.and_self]
  · decide +kernel
theorem ready8 : ready (base roots) (OddTwo.Small.colour z8.1) z8.2 := word lab tri pass8
def z9 : ℕ × Shade := ((recBits% 11 0x1c2584708522a4330e04b035028891020e3005048490820c410510921202284488810c214310610c01482884a090114220310600900c015), 0)
def d9_0 : Data := ⟨![[(4, 1), (1, 6), (3, 8), (6, 4), (8, 3)], [(0, 7), (5, 3), (1, 8), (8, 4), (7, 1)], [(3, 2), (0, 8), (7, 6), (8, 5), (2, 4)], [(8, 1), (6, 7), (4, 4), (2, 8), (7, 3)]], ![[[66], [9, 66], [24, 66]], [[34]], [[5], [136], [5, 136]], [[192]]]⟩
def k9_0 : Cache := ![(recBits% 11 0x1a1b43285508a0f41a82bc4782f0192323644c85902d45a6b4968aac556aa5541e43c4784ca192322560ab1552a8530a514928e518a28cc1923205c0b716c2d45a0ae15a2b0550a915029c5287c0f61e4340670cc1782e85c0b015c2b03f07a0f01b0350640c41802e0440841001d03806c0d019),(recBits% 11 0x68750ba1542683d06786f05e0323644c8169ad25a2b4155aaa552aa0f19e23c0650c9992322640ac1572ac554aa14e29a528a494828e518660ca1902e05b8b61682b8568a915029c3e07b0f41e4340670cc1943205e0ba16c2d0590b015c2003f07c0f01b0350660c81802f05c0840f81e03a0700d81a),(recBits% 11 0x1a1d43285d09a0f415e23c3780c9191b215a8b4d68ad0558aa4f21e33c4784f0194326648c89572ac554aa14e29a530a594a29251ca28cb1943245b0b51682b8568ac1562a8548a814a1f03d87a0f219c328640bc1702d85a0b21602b85507e0f81e83606a0d0198310600bc1082003e0780e01b),(recBits% 11 0x68750da1942e84d08a0f419e13c0646c8990b205a6b45682ab554aa5541e43c6788ca193320560ab15429a530a514929051ca28cc196324640b816c2d45a0ae15a2b0550a915029c530a50f81ec3c0680ca1902f05d0b61682c0560aa0f81e83c06c0d41a0330640c41802f05c0881001f03a06c0d019)]
theorem table9_0 : correct roots z9.1 d9_0 k9_0 = true := by decide +kernel
theorem single9_0 : fast roots z9.1 z9.2 d9_0 k9_0 1 = true := by decide +kernel
def q9_0 := quick z9.1 z9.2 d9_0 k9_0 2
theorem step9_0_0 : (pairRows.take 40).all q9_0 = true := by decide +kernel
theorem step9_0_1 : ((pairRows.drop 40).take 40).all q9_0 = true := by decide +kernel
theorem step9_0_2 : (((pairRows.drop 40).drop 40).take 40).all q9_0 = true := by decide +kernel
theorem step9_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q9_0 = true := by decide +kernel
theorem double9_0 : fast roots z9.1 z9.2 d9_0 k9_0 2 = true := by
  change pairRows.all q9_0 = true
  apply joinRows 40 step9_0_0
  apply joinRows 40 step9_0_1
  apply joinRows 40 step9_0_2
  exact step9_0_3
theorem checked9_0 : check roots z9.1 z9.2 d9_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table9_0 single9_0 double9_0
theorem pass9 : certify roots z9.1 z9.2 d9_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked9_0,Bool.and_self]
  · decide +kernel
theorem ready9 : ready (base roots) (OddTwo.Small.colour z9.1) z9.2 := word lab tri pass9
def z10 : ℕ × Shade := ((recBits% 11 0x3842915209833020540680b01181301504a0540242480888c1112222440859052082804988910c214310610a4120228310540a4140270340640b014), 4)
def d10_0 : Data := ⟨![[(8, 0), (7, 8), (6, 2), (3, 3), (0, 1)], [(5, 0), (1, 5), (8, 2), (2, 3), (4, 7)], [(5, 5), (2, 0), (6, 1), (8, 8), (7, 3)], [(1, 3), (4, 8), (7, 2), (8, 6), (3, 0)]], ![[[9], [65], [9, 80]], [[34], [34, 68]], [[36], [36, 65], [36, 192]], [[24], [24, 34]]]⟩
def k10_0 : Cache := ![(recBits% 11 0x68750da1942e84507a0cf11e1bc0648c8d913205a8b4d692d0558aa9541e43c6784f0194326644ac1572aa550a714d294518a28ca1923205c0b716c2d0570ad1562a8540a714c2943e07a0f21e0340670cc1943205d0b816c2d0580ac1542003d0780d81a0330640bc168220420800f81e03806c0d019),(recBits% 11 0x343a86d0aa1141a82bc4786f09e0bc0646c8990ad35a4b41562ab554aa5541e43c6788f0993324644ab1552a8538a694c294524a394628a330658ca1922e05b0b515c2b4548a814e2983d87a0f21e0330650c81742e05a0b01582a84007a0f01a8340640c41802f05c0b41102003c0740d819),(recBits% 11 0x343a8650ba1542683d06a0af0de0bc0646c8990ad35a4b4555aaa552aa0f21e33c2650c99902b055caa14e296528a414628a330658c91702d8570ad1582ac548a814e2983e07b0f41e43c0680ce1983205e0ba16c2d0590b015c2b0550800fc1f03c06c0d41a0330640c41782e05a0881082003c0740e01b),(recBits% 11 0x1a1d43285d09a0f41a82bc4782f0192323642c816a2d35a0aad54aa83c878cf11e13c064cc91902b055cab1552a8538a694c292520a3946196328648c81702dc5b0b415c2b4558a914e2985287a0f01a0338660c81782e85c0b21602a83f07a0f01a8340660c01782d0440800f81d03806c0d019)]
theorem table10_0 : correct roots z10.1 d10_0 k10_0 = true := by decide +kernel
theorem single10_0 : fast roots z10.1 z10.2 d10_0 k10_0 1 = true := by decide +kernel
def q10_0 := quick z10.1 z10.2 d10_0 k10_0 2
theorem step10_0_0 : (pairRows.take 40).all q10_0 = true := by decide +kernel
theorem step10_0_1 : ((pairRows.drop 40).take 40).all q10_0 = true := by decide +kernel
theorem step10_0_2 : (((pairRows.drop 40).drop 40).take 40).all q10_0 = true := by decide +kernel
theorem step10_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q10_0 = true := by decide +kernel
theorem double10_0 : fast roots z10.1 z10.2 d10_0 k10_0 2 = true := by
  change pairRows.all q10_0 = true
  apply joinRows 40 step10_0_0
  apply joinRows 40 step10_0_1
  apply joinRows 40 step10_0_2
  exact step10_0_3
theorem checked10_0 : check roots z10.1 z10.2 d10_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table10_0 single10_0 double10_0
theorem pass10 : certify roots z10.1 z10.2 d10_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked10_0,Bool.and_self]
  · decide +kernel
theorem ready10 : ready (base roots) (OddTwo.Small.colour z10.1) z10.2 := word lab tri pass10
def z11 : ℕ × Shade := ((recBits% 11 0x1c2148e0540980b011813005069052020e30250889111212420820a21422444808a112220430840c214828850094120230450640c01402604a0900d815), 3)
def d11_0 : Data := ⟨![[(7, 7), (8, 2), (5, 1), (0, 0), (2, 4)], [(7, 2), (6, 0), (5, 4), (4, 1), (8, 7)], [(1, 0), (3, 4), (8, 5), (0, 8), (6, 7)], [(7, 6), (4, 8), (1, 2), (2, 0), (8, 4)]], ![[[5], [5, 34], [5, 160]], [[80], [96], [20, 96]], [[9], [9, 18], [9, 258]], [[6], [258], [20, 258]]]⟩
def k11_0 : Cache := ![(recBits% 11 0x68750da1942a84d07a0af11e1bc2782c9191b215a8b4d692d1558aa9549e43c6780c9992322640ab9562aa550a714d29852ca514928c514660cb1923205b8b51682b8568ab1522985287c0f61e83c0670cc1942f05d0b816c2d0590ae1582a83f07c0f41e03606a0cc1903105e0b81082003e0780d819),(recBits% 11 0x686d0ca1742a84507a0d415e23c3784c9191b215a8b4968aac556aa8f21e3328640ac1572ac550a714d298528a494728a330658c91902e05b8b51682b4558aa1522a0530a50f81e83c8660ca1902f05c0b61682c8570ac1542003f07c0f41e0360680cc1903005e0b8168220420800f81e03a0700d81a),(recBits% 11 0x343a86d0ba1341a82bc3782f0192322642c816a2d35a4b45682ac556aa8f19e23c2780c999232055cab1552a8534a614b28e518a28cc196328640b816e2d85a8b415a2b0558a914c2943e07b0f41e0338660ca1902f05d0b61642b8560aa1001f83c06c0d41a02f05a0881001f03a06c0d019),(recBits% 11 0xd0da1742283d06a0af11e1bc2782c9191b225a8b4d692ac554aa4f21e33c2780c9992320560ab15529c534a594a292520a394628a330658ca1922e05b0b51682b8568ab1542a4540a714c2943e07b0f01a0330640bc1742d0590b015c2003e07a0f01b0350660c81883005e0b81682203c0740d019)]
theorem table11_0 : correct roots z11.1 d11_0 k11_0 = true := by decide +kernel
theorem single11_0 : fast roots z11.1 z11.2 d11_0 k11_0 1 = true := by decide +kernel
def q11_0 := quick z11.1 z11.2 d11_0 k11_0 2
theorem step11_0_0 : (pairRows.take 40).all q11_0 = true := by decide +kernel
theorem step11_0_1 : ((pairRows.drop 40).take 40).all q11_0 = true := by decide +kernel
theorem step11_0_2 : (((pairRows.drop 40).drop 40).take 40).all q11_0 = true := by decide +kernel
theorem step11_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q11_0 = true := by decide +kernel
theorem double11_0 : fast roots z11.1 z11.2 d11_0 k11_0 2 = true := by
  change pairRows.all q11_0 = true
  apply joinRows 40 step11_0_0
  apply joinRows 40 step11_0_1
  apply joinRows 40 step11_0_2
  exact step11_0_3
theorem checked11_0 : check roots z11.1 z11.2 d11_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table11_0 single11_0 double11_0
theorem pass11 : certify roots z11.1 z11.2 d11_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked11_0,Bool.and_self]
  · decide +kernel
theorem ready11 : ready (base roots) (OddTwo.Small.colour z11.1) z11.2 := word lab tri pass11
def batch : Palette := [z8, z9, z10, z11]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready8
  · exact ready9
  · exact ready10
  · exact ready11
end EFL13M33Three.QuadNine.OddFour.Cells.Y6.B8
