module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y6.B28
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

def z28 : ℕ × Shade := ((recBits% 11 0x1c25846914c2981016022814849052022041e60ca09112204288490820c410508a0124228448840c6140248480520981281a0300580a814), 0)
def d28_0 : Data := ⟨![[(4, 6), (2, 8), (1, 4), (7, 3), (8, 1)], [(3, 7), (6, 1), (8, 8), (0, 4), (2, 2)], [(5, 7), (3, 5), (8, 2), (7, 4), (6, 6)], [(1, 1), (7, 5), (8, 7), (0, 2), (4, 4)]], ![[[18], [20]], [[5], [5, 96]], [[160], [9, 160], [65, 160]], [[144], [10, 144], [33, 144]]]⟩
def k28_0 : Cache := ![(recBits% 11 0x1a1b42e85507a0d415e23c2782f0192322642c816a2d25a2aa954aa83c878cf11e032864cc91912b0558aa14e29a52ca514929051ca3145198328648c81702dc5a0ae15a2ac540a714c2943e07b0f419c3305e0b61642c0570ac1001f83e0780d81a8330640c41802f05c0881081e03a0700d819),(recBits% 11 0x68750da1742a84d06a0af11e1bc2780c8d91321640b5169ad25a2ab155aaa3c878cf0193324640ab9562a8538a694c29251ca28cc196328648b616a2d0570ad1582ac550a914e2943e07b0f219c330640bc1742e05b0b41642b8560aa0fc1f03d06a0d01983105e0b81082003e0780d81a),(recBits% 11 0xd0ea1b42e85509a1141a82bc2782f01923215a8b4968aac554aa0f19e23c264cc89902ae558aa95429a530a594828e514660cb1942e05b0b515a2b0558a915029c5307c0f61e83c0680ce198328640bc1742e05b0b41642c0570ac1542003f07c0f01b0350640c01782d0440841001e03a0700d81a),(recBits% 11 0x1a1d43685d09a0d415e23c3784f0192322640b4d682ac556aa8f21e33c4784f0192322640ac1572ac554aa14e29a52ca494728a330658ca1923205b8b616a2d0570ad1582ac548a714c1ec3d0790f019c330650ba1702d8570ac1542003f07c0f41e0360680cc1882f05c0b4110210400740d019)]
theorem table28_0 : correct roots z28.1 d28_0 k28_0 = true := by decide +kernel
theorem single28_0 : fast roots z28.1 z28.2 d28_0 k28_0 1 = true := by decide +kernel
def q28_0 := quick z28.1 z28.2 d28_0 k28_0 2
theorem step28_0_0 : (pairRows.take 40).all q28_0 = true := by decide +kernel
theorem step28_0_1 : ((pairRows.drop 40).take 40).all q28_0 = true := by decide +kernel
theorem step28_0_2 : (((pairRows.drop 40).drop 40).take 40).all q28_0 = true := by decide +kernel
theorem step28_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q28_0 = true := by decide +kernel
theorem double28_0 : fast roots z28.1 z28.2 d28_0 k28_0 2 = true := by
  change pairRows.all q28_0 = true
  apply joinRows 40 step28_0_0
  apply joinRows 40 step28_0_1
  apply joinRows 40 step28_0_2
  exact step28_0_3
theorem checked28_0 : check roots z28.1 z28.2 d28_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table28_0 single28_0 double28_0
theorem pass28 : certify roots z28.1 z28.2 d28_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked28_0,Bool.and_self]
  · decide +kernel
theorem ready28 : ready (base roots) (OddTwo.Small.colour z28.1) z28.2 := word lab tri pass28
def z29 : ℕ × Shade := ((recBits% 11 0x384b08d22a434826040980d011802814868891020e2844488810921041c51093114220430850c214828850094124228440620c015815), 2)
def d29_0 : Data := ⟨![[(5, 3), (8, 4), (7, 7), (0, 1), (4, 0)], [(1, 1), (5, 7), (8, 0), (2, 4), (6, 6)], [(3, 6), (0, 7), (7, 3), (2, 1), (8, 8)], [(4, 5), (3, 1), (1, 7), (7, 0), (8, 3)]], ![[[17]], [[6], [96], [6, 33]], [[12], [12, 65], [12, 257]], [[136], [66, 136]]]⟩
def k29_0 : Cache := ![(recBits% 11 0x68750da1942a84d07a0af11e0bc0648c8d90ad35a2b41562ab552aa0f19e23c264cc91902b055cab1552a8538a694c296524a394628a330658ca1702dc5b0b515c2b4560ab15229c5307b0f41e43c0670ca1902e85c0b61682b8560800fc1f03d06c0d41a0330640bc1702d0420800f81e03a06c0d019),(recBits% 11 0xd0ea1b42e84d08a0d415e1bc2782c9191b22640b5169ad25a2b41562ab554aa5541e33c0648c89902ac554aa14d29852ca414728c514660ca1902e05b0b415c2b4560a814e2943e07b0f41e43c0680cc1902e85c0b61642c0570ac1542003e07a0f01b0350680cc1883005c0b41101f03a06c0d019),(recBits% 11 0xd0da1942e85508a0f415e23c1780c9191b21640b4d68ad0558aad549e43c6788f09e032864cc9191320560ab1552a8538a694b294520a394519832c650c916c2d45a0ae15a2b0558aa1522a05387c0f61e83c8680cc1902f05d0b816c2c8580aa1001e8350680cc1883005e0881001f03c0740d819),(recBits% 11 0x1a1b42e85508a0f419e23c2780c9191321640b51692d1558aa8f21e23c2780ca193324644ac1572ac554a694b294524a414728c514660cb1943205c0b716c2d45a0ae15a2ac548a814e2985287c0f61e8340670ca1782e85b0b015c2b03f07c0f01b0350640c41782d04407c0f01d03806c0d019)]
theorem table29_0 : correct roots z29.1 d29_0 k29_0 = true := by decide +kernel
theorem single29_0 : fast roots z29.1 z29.2 d29_0 k29_0 1 = true := by decide +kernel
def q29_0 := quick z29.1 z29.2 d29_0 k29_0 2
theorem step29_0_0 : (pairRows.take 40).all q29_0 = true := by decide +kernel
theorem step29_0_1 : ((pairRows.drop 40).take 40).all q29_0 = true := by decide +kernel
theorem step29_0_2 : (((pairRows.drop 40).drop 40).take 40).all q29_0 = true := by decide +kernel
theorem step29_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q29_0 = true := by decide +kernel
theorem double29_0 : fast roots z29.1 z29.2 d29_0 k29_0 2 = true := by
  change pairRows.all q29_0 = true
  apply joinRows 40 step29_0_0
  apply joinRows 40 step29_0_1
  apply joinRows 40 step29_0_2
  exact step29_0_3
theorem checked29_0 : check roots z29.1 z29.2 d29_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table29_0 single29_0 double29_0
theorem pass29 : certify roots z29.1 z29.2 d29_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked29_0,Bool.and_self]
  · decide +kernel
theorem ready29 : ready (base roots) (OddTwo.Small.colour z29.1) z29.2 := word lab tri pass29
def z30 : ℕ × Shade := ((recBits% 11 0x708e10a4730a6040a602a091122041c834c098028444888910210418820a0114224440870c4184298490901141902604a0900c814), 0)
def d30_0 : Data := ⟨![[(0, 4), (7, 1), (8, 2), (4, 7), (2, 6)], [(8, 6), (3, 2), (7, 8), (1, 5), (4, 1)], [(0, 3), (1, 8), (5, 6), (8, 1), (7, 7)], [(2, 5), (3, 3), (5, 2), (6, 6), (8, 7)]], ![[[5], [17]], [[24], [136]], [[33], [34], [5, 34]], [[68], [96], [40, 68]]]⟩
def k30_0 : Cache := ![(recBits% 11 0x68750da1742684506788f0de0324646c896a2d25a0ab155aaa550790f19e23c2780ca192322558aa95429c534a614a292520a394619832c650c816e2d85a8b415c2b0558aa1522a0538a60f41e43c0660ca1902f05c0b61682c85607e0f81e83606a0d0198320620bc1702103e0780e01b),(recBits% 11 0xd0ea1942e84d08a0f419e23c3780c9191b21640b4d68ad0558aa0f21e33c4784f0193324644c81582ae558aa95429852ca514928e518a28cb1943205c0b716c2d45a0ae1582ac550a91502985287b0f419c328640b816c2d0580ae1542003f07c0f01b0340640c41802f05a0881001e03806c0d019),(recBits% 11 0xd0ea1942a84d07a0cf0de13c1780c8d90b205a6b4968ad0556aa954aa83c878cf0994326648c89902ae558aa95429c530a514929051ca30cc1923205c0b716a2d0568aa1522a03e07b0f21e0340670cc1902f05d0b81642c0570ac1001f83e07a0f01b0350680c81802f05c0881082003c0740d81a),(recBits% 11 0x34368650ba1542283d06a0af11e0bc0648c8d90b205a8b4d692d15a0ab155aaa3c8780ca192322640ab15529c530a594a29251ca30cc1963205c0b716a2b4558aa1522a0530a50f81e83c0680ce1983285e0ba1702d0590b01582a84007e0f81b0350680c81802f05a0881081f03a0700d81a)]
theorem table30_0 : correct roots z30.1 d30_0 k30_0 = true := by decide +kernel
theorem single30_0 : fast roots z30.1 z30.2 d30_0 k30_0 1 = true := by decide +kernel
def q30_0 := quick z30.1 z30.2 d30_0 k30_0 2
theorem step30_0_0 : (pairRows.take 40).all q30_0 = true := by decide +kernel
theorem step30_0_1 : ((pairRows.drop 40).take 40).all q30_0 = true := by decide +kernel
theorem step30_0_2 : (((pairRows.drop 40).drop 40).take 40).all q30_0 = true := by decide +kernel
theorem step30_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q30_0 = true := by decide +kernel
theorem double30_0 : fast roots z30.1 z30.2 d30_0 k30_0 2 = true := by
  change pairRows.all q30_0 = true
  apply joinRows 40 step30_0_0
  apply joinRows 40 step30_0_1
  apply joinRows 40 step30_0_2
  exact step30_0_3
theorem checked30_0 : check roots z30.1 z30.2 d30_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table30_0 single30_0 double30_0
theorem pass30 : certify roots z30.1 z30.2 d30_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked30_0,Bool.and_self]
  · decide +kernel
theorem ready30 : ready (base roots) (OddTwo.Small.colour z30.1) z30.2 := word lab tri pass30
def z31 : ℕ × Shade := ((recBits% 11 0x384e6040a80ac0120a2241c834c11812845008890a212420838a312424448089110218310610c0148228440620c0148260480680c014), 2)
def d31_0 : Data := ⟨![[(6, 3), (0, 7), (8, 6), (4, 8), (2, 0)], [(5, 5), (6, 4), (8, 7), (3, 6), (7, 3)], [(1, 1), (0, 0), (4, 6), (8, 5), (7, 7)], [(7, 5), (8, 3), (2, 6), (3, 1), (1, 8)]], ![[[17], [65]], [[96], [136], [36, 136]], [[18]], [[6], [12]]]⟩
def k31_0 : Cache := ![(recBits% 11 0x343a86d0ba1542684505788f0de13c1646c8990b205a8b4968ad0558aad552a9550790f19e1328648c89572ac554a714d298524a38cc194324640b716c2d0570ad1582ac548a814e2943e07a0f0198328640b816c2d0590ae0fc1f03d06c0d41a0330640c41802f05a0841001f03c0700d819),(recBits% 11 0x68750da1542684506a0af0de13c0646c8990ad35a4b45682aa550790f1194326648ac1572ac550a714d294524a414728a330650c91702dc5a8ad1582ac548a814e1f03c8780d019c330640bc1742e05b0b41602b8560aa0f81e83c06c0d0198320620bc170220420800f81d03806c0d019),(recBits% 11 0xd0ea1942e84d07a0af0de13c1646c89902d35a2b4155aaa552aa0f21e33c2780ca191320560ab9562aa550a694c296524a414728a330658ca1923205b8b616a2d0570ad1582ac548a814e2943d8790f01a0338650c81782e8590b01542003f07c0f41e03606a0d01983105e0b41102003e0740e01b),(recBits% 11 0xd0da1942a84d08a0f415e23c2782c9191b22642b5169ad25a2ab1552a93c878cf09e032864cc91912b055caa95429a530a594a29051ca3145194324640b816e2d45a0ad1582a8548a814e2985287c0f41e43c0680ce1943205d0b816c2d0590b015c2a8400780d0198320620bc1702103e0740d019)]
theorem table31_0 : correct roots z31.1 d31_0 k31_0 = true := by decide +kernel
theorem single31_0 : fast roots z31.1 z31.2 d31_0 k31_0 1 = true := by decide +kernel
def q31_0 := quick z31.1 z31.2 d31_0 k31_0 2
theorem step31_0_0 : (pairRows.take 40).all q31_0 = true := by decide +kernel
theorem step31_0_1 : ((pairRows.drop 40).take 40).all q31_0 = true := by decide +kernel
theorem step31_0_2 : (((pairRows.drop 40).drop 40).take 40).all q31_0 = true := by decide +kernel
theorem step31_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q31_0 = true := by decide +kernel
theorem double31_0 : fast roots z31.1 z31.2 d31_0 k31_0 2 = true := by
  change pairRows.all q31_0 = true
  apply joinRows 40 step31_0_0
  apply joinRows 40 step31_0_1
  apply joinRows 40 step31_0_2
  exact step31_0_3
theorem checked31_0 : check roots z31.1 z31.2 d31_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table31_0 single31_0 double31_0
theorem pass31 : certify roots z31.1 z31.2 d31_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked31_0,Bool.and_self]
  · decide +kernel
theorem ready31 : ready (base roots) (OddTwo.Small.colour z31.1) z31.2 := word lab tri pass31
def batch : Palette := [z28, z29, z30, z31]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready28
  · exact ready29
  · exact ready30
  · exact ready31
end EFL13M33Three.QuadNine.OddFour.Cells.Y6.B28
