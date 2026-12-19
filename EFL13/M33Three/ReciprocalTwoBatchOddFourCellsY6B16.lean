module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0xe13a4530a60409808c0980a8150090111221440838a09122204248410714024848890114224428610c01482884a0921201882604a0600a814), 1)
def d16_0 : Data := ⟨![[(3, 8), (0, 5), (8, 6), (7, 2), (2, 0)], [(4, 8), (7, 5), (0, 7), (8, 3), (2, 4)], [(8, 7), (1, 5), (5, 8), (4, 4), (7, 0)], [(5, 4), (8, 0), (1, 8), (3, 5), (6, 7)]], ![[[9], [12]], [[5]], [[18], [18, 96], [18, 160]], [[10], [96], [10, 36]]]⟩
def k16_0 : Cache := ![(recBits% 11 0x343a85d0aa1342282bc4782f0192322642c816a2d25a2b41562aa55278cf11e13c0650c919132055cab15429c534a614b294524a414719832c650c916e2d85a8b415c2b4558aa15229c5287c0f61e83c8670ca1902f05d0b816c2d0580ae1541f03d06a0d0198310600841001f03c0700d819),(recBits% 11 0x343a8650ba1542683505788f0de13c0648c89902d45a6b49562ab550790f19e23c2780ca193324644ab9562a8538a614b294524a414619832c650c91902dc5a8b415c2b4560ab1542a4540a614a1f03d0790ce1983285e0ba16c2c8580ac0fc1f03d0780d81a8340660c81883005c0b41082003e0780d019),(recBits% 11 0x1a1d43686509a1141e833c3784f05e0323642c81692d15a0aad552a93c6784f0194324644c81582ae558aa14e29a530a5149290518a28cc196324640b816e2d4570ad1542a4540a614a1f03d0790f01a0330650c81782e0570ac1542003f07c0f41e0350680c81883005e0b8168220420800f01d03806c0d019),(recBits% 11 0x68750da1542684507a0af0de13c1780c9191b22642b5169ad25a2b41552a955078cf1193324644c81562aa550a694b294520a3145198328648b716c2d4570ad1562a4540a714c1f03d0790f01a0338660ca1902e85b0b41642c0570aa1001f03d0780d81903105e0b81682204207c0f01d03806c0d019)]
theorem table16_0 : correct roots z16.1 d16_0 k16_0 = true := by decide +kernel
theorem single16_0 : fast roots z16.1 z16.2 d16_0 k16_0 1 = true := by decide +kernel
def q16_0 := quick z16.1 z16.2 d16_0 k16_0 2
theorem step16_0_0 : (pairRows.take 40).all q16_0 = true := by decide +kernel
theorem step16_0_1 : ((pairRows.drop 40).take 40).all q16_0 = true := by decide +kernel
theorem step16_0_2 : (((pairRows.drop 40).drop 40).take 40).all q16_0 = true := by decide +kernel
theorem step16_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q16_0 = true := by decide +kernel
theorem double16_0 : fast roots z16.1 z16.2 d16_0 k16_0 2 = true := by
  change pairRows.all q16_0 = true
  apply joinRows 40 step16_0_0
  apply joinRows 40 step16_0_1
  apply joinRows 40 step16_0_2
  exact step16_0_3
theorem checked16_0 : check roots z16.1 z16.2 d16_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table16_0 single16_0 double16_0
theorem pass16 : certify roots z16.1 z16.2 d16_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked16_0,Bool.and_self]
  · decide +kernel
theorem ready16 : ready (base roots) (OddTwo.Small.colour z16.1) z16.2 := word lab tri pass16
def z17 : ℕ × Shade := ((recBits% 11 0x1c27482614c198102604302602a0540222440838c0943214420831052082484808b10c214310510a0120228320620a4128240340640c014), 0)
def d17_0 : Data := ⟨![[(5, 1), (6, 3), (3, 7), (4, 5), (8, 4)], [(1, 6), (2, 4), (7, 2), (0, 8), (8, 5)], [(5, 4), (8, 2), (0, 5), (7, 7), (4, 6)], [(8, 6), (3, 8), (2, 2), (6, 4), (7, 1)]], ![[[24], [24, 96], [24, 160]], [], [[17], [33], [17, 160]], [[12], [192], [10, 192]]]⟩
def k17_0 : Cache := ![(recBits% 11 0x686d0ca1542283d06a0af11e1bc2780c9191b225a8b4968ad0558aa5541e43c6788ca192320560ab9562a8538a614a292520a28cc1963245c0b616a2b8568ac1562a4540a714c1e43c0680cc1902f05c0b61642b8560aa1001f83d0780d81a8330640c41802d0440840f81e03a0700d81a),(recBits% 11 0x1a1b43285d07a0d415e23c3782c9191b21640b5169ad15a0aad54aa83c878cf09e0328648c89902b055cab15429a530a594928e518a28cc196328648c816e2d85a0ae1582ac548a714c1f03d87a0f01a0338660c81782e85c0b61642b0550800fc1f03606a0cc1882f05c0b4110210400740d819),(recBits% 11 0x1a1d4368650aa1342282bc2782f0192322642b4968ad0558aa5541e43c6788c9992322640ac1572ac554aa14e29a52ca514928c514660cb1943245c0b716a2b8568ac1562a05307b0f41e4338660ca1902e85c0b61682c05507e0f81e83c06c0d41a0320620c01702d0440800f81e03a0700d019),(recBits% 11 0xd0ea1b43285d09a1141e833c2782c8d91321640b4d692d15a0aad552a83c8784f0194324640ac1552a8538a614b294524a394628a330658ca1902e05b8b51682b8568ac1542a4540a714c1f03d0780d019c328640ba1702d85a0b21602b0550800fc1b0350640c41802f05a0881081f03c0700d019)]
theorem table17_0 : correct roots z17.1 d17_0 k17_0 = true := by decide +kernel
theorem single17_0 : fast roots z17.1 z17.2 d17_0 k17_0 1 = true := by decide +kernel
def q17_0 := quick z17.1 z17.2 d17_0 k17_0 2
theorem step17_0_0 : (pairRows.take 40).all q17_0 = true := by decide +kernel
theorem step17_0_1 : ((pairRows.drop 40).take 40).all q17_0 = true := by decide +kernel
theorem step17_0_2 : (((pairRows.drop 40).drop 40).take 40).all q17_0 = true := by decide +kernel
theorem step17_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q17_0 = true := by decide +kernel
theorem double17_0 : fast roots z17.1 z17.2 d17_0 k17_0 2 = true := by
  change pairRows.all q17_0 = true
  apply joinRows 40 step17_0_0
  apply joinRows 40 step17_0_1
  apply joinRows 40 step17_0_2
  exact step17_0_3
theorem checked17_0 : check roots z17.1 z17.2 d17_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17_0 single17_0 double17_0
theorem pass17 : certify roots z17.1 z17.2 d17_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked17_0,Bool.and_self]
  · decide +kernel
theorem ready17 : ready (base roots) (OddTwo.Small.colour z17.1) z17.2 := word lab tri pass17
def z18 : ℕ × Shade := ((recBits% 11 0x690d209853066040880d01181301600a0d20222440838c01422824448510820e28849090112220430850c6144280450640c4148240360580a814), 1)
def d18_0 : Data := ⟨![[(1, 6), (4, 5), (8, 4), (3, 0), (7, 3)], [(6, 4), (3, 7), (0, 0), (8, 2), (7, 6)], [(0, 3), (5, 2), (4, 4), (6, 0), (8, 8)], [(2, 4), (7, 2), (1, 7), (8, 6), (5, 0)]], ![[[18], [136]], [[192], [17, 192], [192, 257]], [[17], [65], [40, 65]], []]⟩
def k18_0 : Cache := ![(recBits% 11 0xd0ea1b42e84d08a0af0de13c1780c8d91321640b4d692d0554aa0f21e33c4784f0194326648ac1572ac554aa14e29a530a494828e518a28cc1923205c0b716c2d0568ac1562a4540a714c1f03d0780ce1983205e0b81642c0570aa1001f03d06c0d01983105e0b8168220420800f81d03806c0d019),(recBits% 11 0x68750ca1742a84d06a0af0de1323644c85902d35a4b45682ab554aa0f21e33c4784c9992322560ab15529c534a614b292520a30cc1963285c0b716c2d45a0ae15a2b0558aa1502985287c0f61e83c0680ce198328640bc1742d85a0b21582a83f07c0f01b0340640c41802d0440841001f03c0740e019),(recBits% 11 0x34368650ba1542283d06788f09e0bc0646c89902d45a6b45682ac556aa954aa83c8788f0194322640ac1562a8538a614b29451ca30cc1963205c0b716c2d0570ad1582a4540a70f61e43c0680ce1942f05b0b41642c04007e0f81e83c06c0d41a0320620c01782e0420800f81e03a0700d81a),(recBits% 11 0x68750ba1542683d06a0af11e1bc0646c89902d45a6b49682ac556aa9541e33c4784f0194324644c81582ae558a714d296528a494828e518a28cb1943245b8b616a2b4558aa14e2985287c0f61e83c8780d019c330650ba16c2d0590b015c2a84007c0f41b0350640c41802f05c0b41102103e0740e01a)]
theorem table18_0 : correct roots z18.1 d18_0 k18_0 = true := by decide +kernel
theorem single18_0 : fast roots z18.1 z18.2 d18_0 k18_0 1 = true := by decide +kernel
def q18_0 := quick z18.1 z18.2 d18_0 k18_0 2
theorem step18_0_0 : (pairRows.take 40).all q18_0 = true := by decide +kernel
theorem step18_0_1 : ((pairRows.drop 40).take 40).all q18_0 = true := by decide +kernel
theorem step18_0_2 : (((pairRows.drop 40).drop 40).take 40).all q18_0 = true := by decide +kernel
theorem step18_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q18_0 = true := by decide +kernel
theorem double18_0 : fast roots z18.1 z18.2 d18_0 k18_0 2 = true := by
  change pairRows.all q18_0 = true
  apply joinRows 40 step18_0_0
  apply joinRows 40 step18_0_1
  apply joinRows 40 step18_0_2
  exact step18_0_3
theorem checked18_0 : check roots z18.1 z18.2 d18_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table18_0 single18_0 double18_0
theorem pass18 : certify roots z18.1 z18.2 d18_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked18_0,Bool.and_self]
  · decide +kernel
theorem ready18 : ready (base roots) (OddTwo.Small.colour z18.1) z18.2 := word lab tri pass18
def z19 : ℕ × Shade := ((recBits% 11 0x384290cc28150260440680ac094128148288910a2041e60ca09402144248310520828450092122240430840c6148280480640c4150280480680a814), 6)
def d19_0 : Data := ⟨![[(0, 2), (6, 5), (3, 4), (8, 0), (5, 1)], [(2, 2), (7, 5), (0, 4), (8, 8), (1, 3)], [(8, 3), (5, 2), (4, 7), (2, 8), (7, 0)], [(3, 0), (6, 1), (7, 3), (8, 5), (1, 2)]], ![[[9], [33], [9, 68]], [[5], [6]], [[36], [144], [5, 144]], [[10], [10, 80], [10, 192]]]⟩
def k19_0 : Cache := ![(recBits% 11 0x343a8650ba1542683d06788f0de0323644c85902d45a6b4968aac556aa5541e33c4780ca193324640ac1562a8538a694c294524a4147196324640b716c2d45a0ac1562a8540a70f81ec3c8780d019c330640ba1702d85a0b215c2b04007e0f41e03606a0c81802e0440840f81e03a0700d81a),(recBits% 11 0xd0ca1742a84d06a0af11e1bc0648c8d913205a8b4d692ac556aa9541e43c4784f0193324644c81582ae558aa94d29852ca5149290518a28cb194324640b816e2d85a8ad1582ac550a91502943e07a0f21e0340670cc1742e05b0b41642c0560aa1001f83e07a0d41a0320620c01702d04207c0e01a),(recBits% 11 0x343a86d0ba1342283d06786f09e0bc0646c89902d35a0aad54aa83c8788f0194326644ab1552a8538a694c296528a494828c514660cb1942e05a0ad1582a8548a814e2943e0790f01a0328640bc1742d85a0b01582a84007c0f41e03606a0d0198320620c01782e05a0881001f03c0740d81a),(recBits% 11 0x1a1942e85509a0f41a82bc4786f0192323642c8169ad15a0ab155aa93c878cf11e032864cc81582ae558a694c294524a414728a330658c91702dc5b0b51682b4560ab15229c530a50f81ec3d0790d0198328640ba1702d0590b015c2b04007e0f81e8340660c41802f0420800f81e03a0700d019)]
theorem table19_0 : correct roots z19.1 d19_0 k19_0 = true := by decide +kernel
theorem single19_0 : fast roots z19.1 z19.2 d19_0 k19_0 1 = true := by decide +kernel
def q19_0 := quick z19.1 z19.2 d19_0 k19_0 2
theorem step19_0_0 : (pairRows.take 40).all q19_0 = true := by decide +kernel
theorem step19_0_1 : ((pairRows.drop 40).take 40).all q19_0 = true := by decide +kernel
theorem step19_0_2 : (((pairRows.drop 40).drop 40).take 40).all q19_0 = true := by decide +kernel
theorem step19_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q19_0 = true := by decide +kernel
theorem double19_0 : fast roots z19.1 z19.2 d19_0 k19_0 2 = true := by
  change pairRows.all q19_0 = true
  apply joinRows 40 step19_0_0
  apply joinRows 40 step19_0_1
  apply joinRows 40 step19_0_2
  exact step19_0_3
theorem checked19_0 : check roots z19.1 z19.2 d19_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table19_0 single19_0 double19_0
theorem pass19 : certify roots z19.1 z19.2 d19_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked19_0,Bool.and_self]
  · decide +kernel
theorem ready19 : ready (base roots) (OddTwo.Small.colour z19.1) z19.2 := word lab tri pass19
def batch : Palette := [z16, z17, z18, z19]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready16
  · exact ready17
  · exact ready18
  · exact ready19
end EFL13M33Three.QuadNine.OddFour.Cells.Y6.B16
