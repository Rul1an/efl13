module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B144
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z144 : ℕ × Shade := ((recBits% 11 0x3a0b40d418630c205c06614c2110a1340a810c0980224418829041802885009110e188308520a2140250460880a8148280480600700d), 0)
def d144_0 : Data := ⟨![[(6, 6), (4, 8), (7, 1), (8, 7), (3, 4)], [(6, 8), (8, 5), (5, 4), (7, 7), (1, 3)], [(2, 5), (6, 1), (0, 2), (4, 3), (3, 8)], [(2, 6), (5, 7), (7, 4), (1, 2), (8, 1)]], ![[[24]], [[96], [258]], [[9], [17], [9, 20]], [[6], [36], [36, 257]]]⟩
def k144_0 : Cache := ![(recBits% 11 0x1a1d43285507a0d4156a2d35a0aad54aa8530a5d4a289510a19429e43c6788f096b2d45a4ab9562aa524a39461e83cc780cb194324640b816e2d85a8b415c2b4560ab1542a4540a714a1ec3d0680cc1902e85c0b41642c0570aa0d0198320600b81682204207c0f01d03806c0d01902604808810),(recBits% 11 0xd0da19426845055a8b4968ad0558aa954aa8530a594aa8750ca14f19e12d85acb51692b055caa94928e5187a0f31e23c0660cb1902e05b8b51682b4558aa1522a05307c0f61e83c8780d0198328640ba16c2d0590b015c2a8340660c81883005e0b81682104007c0f01d03806c0d0190240440800f),(recBits% 11 0x686d0ca1742a84d08a0d4156a2d25a2b4155aa9550a5d4b295512a19429e43c4780b596a2d0560ab956292520a28f41e43c0658ca1922e05b8b515c2b4560ab1542a0530a50f41e43c0680cc1942f05c0b61682c85606a0d0198320600b4110210400740e01a0260480800f),(recBits% 11 0x343285d0aa1141a82ad45a6b45682ac552aa14c29752aa254428650a790f19e23c05b0b596a2d25a0ac1572aa524a414728a3cc790f019832c650c81702d8570ac1542a4540a714a1f03d87a0f21a0338660bc16c2d0590b015c2b05506c0d01903005e0b81682003e0740e01b03404c08810)]
theorem table144_0 : correct roots z144.1 d144_0 k144_0 = true := by decide +kernel
theorem single144_0 : fast roots z144.1 z144.2 d144_0 k144_0 1 = true := by decide +kernel
def q144_0 := quick z144.1 z144.2 d144_0 k144_0 2
theorem step144_0_0 : (pairRows.take 40).all q144_0 = true := by decide +kernel
theorem step144_0_1 : ((pairRows.drop 40).take 40).all q144_0 = true := by decide +kernel
theorem step144_0_2 : (((pairRows.drop 40).drop 40).take 40).all q144_0 = true := by decide +kernel
theorem step144_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q144_0 = true := by decide +kernel
theorem double144_0 : fast roots z144.1 z144.2 d144_0 k144_0 2 = true := by
  change pairRows.all q144_0 = true
  apply joinRows 40 step144_0_0
  apply joinRows 40 step144_0_1
  apply joinRows 40 step144_0_2
  exact step144_0_3
theorem checked144_0 : check roots z144.1 z144.2 d144_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table144_0 single144_0 double144_0
theorem pass144 : certify roots z144.1 z144.2 d144_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked144_0,Bool.and_self]
  · decide +kernel
theorem ready144 : ready (base roots) (OddTwo.Small.colour z144.1) z144.2 := word lab tri pass144
def z145 : ℕ × Shade := ((recBits% 11 0x740e80a870c204b0a4849011122144081cc0912220410600a31242444508810c184290510a01182282a0520941201b02a0380680c), 8)
def d145_0 : Data := ⟨![[(4, 4), (8, 6), (1, 3), (0, 5), (6, 7)], [(5, 7), (3, 4), (2, 3), (7, 6), (8, 5)], [(3, 5), (2, 4), (8, 7), (4, 3), (7, 1)], [(7, 2), (6, 3), (1, 1), (8, 4), (5, 0)]], ![[[3], [17]], [[36], [136], [68, 136]], [[20], [136], [144]], [[96], [258], [72, 258]]]⟩
def k145_0 : Cache := ![(recBits% 11 0x343a86d0aa1341e82ad45a4b4555aaa552aa14c29752ca554a28950ea19429e33c4784f016b2d45a4b41562aa550a394628a3d0798f21e2330658ca1923205c0b716c2d0570ab1542a4538a60f81ec3d0790ce1983285e0ba16c2c85706c0d41903105c0b41102103e0780e81b0340640800f),(recBits% 11 0xd0da1942e85508a0f41a82ad25a2b41562aa530a554a28950ea19429e43c6788f096c2d65a8b41572aa550a494828e518a28f41e63c8788cc1963285c0b515a2b0558a915029c3e07b0f41e0340670ca1782e85c0b61682c8570ac1541b0340640c41802d0440840f81e03a0700d01902604808810),(recBits% 11 0x68750da1742a84d08a0d415692d1556aa54ba96528a2143a8650a790f19e23c2780b616b2d45a4ac1572ac520a394628a3c8788f019832c650c91702dc5b0b415c2b4560ab1522a0538a50f81e83c8680c81782e05b0b41642b8560aa0d81a8340660c41782e0440841001e03a0700d8190260480800f),(recBits% 11 0x68750ba0f41a82ad45a6b4968aac556aa954a9752ca5544a8850ea18f19e22d65a8b41582ae558aa149290514798f11e032c650c91902dc5b0b51682b4558aa14e2985287c0f61e83c8680ce198328640ba16c2d0590b015c2b05506c0d4198320620c01782d0440840f81e03a0700d81a0260480800f)]
theorem table145_0 : correct roots z145.1 d145_0 k145_0 = true := by decide +kernel
theorem single145_0 : fast roots z145.1 z145.2 d145_0 k145_0 1 = true := by decide +kernel
def q145_0 := quick z145.1 z145.2 d145_0 k145_0 2
theorem step145_0_0 : (pairRows.take 40).all q145_0 = true := by decide +kernel
theorem step145_0_1 : ((pairRows.drop 40).take 40).all q145_0 = true := by decide +kernel
theorem step145_0_2 : (((pairRows.drop 40).drop 40).take 40).all q145_0 = true := by decide +kernel
theorem step145_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q145_0 = true := by decide +kernel
theorem double145_0 : fast roots z145.1 z145.2 d145_0 k145_0 2 = true := by
  change pairRows.all q145_0 = true
  apply joinRows 40 step145_0_0
  apply joinRows 40 step145_0_1
  apply joinRows 40 step145_0_2
  exact step145_0_3
theorem checked145_0 : check roots z145.1 z145.2 d145_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table145_0 single145_0 double145_0
theorem pass145 : certify roots z145.1 z145.2 d145_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked145_0,Bool.and_self]
  · decide +kernel
theorem ready145 : ready (base roots) (OddTwo.Small.colour z145.1) z145.2 := word lab tri pass145
def z146 : ℕ × Shade := ((recBits% 11 0xe81d0150a18c0680ac2120a2244284d0320430648890112222308608c01402484508910a1843004a0901101502604a0900d0190300540a00f), 6)
def d146_0 : Data := ⟨![[(5, 5), (8, 8), (7, 7), (1, 3), (3, 0)], [(5, 0), (8, 5), (1, 2), (7, 4), (6, 3)], [(3, 8), (6, 2), (8, 7), (2, 1), (7, 0)], [(0, 4), (4, 8), (6, 7), (8, 1), (2, 5)]], ![[[258], [48, 258], [129, 258]], [[258]], [[132]], [[17], [6, 17], [17, 72]]]⟩
def k146_0 : Cache := ![(recBits% 11 0x68650aa1342283d055a8b4d68ad0556aa55429852ea5144a8850c790f19e22d65a8b49582ae558aa95429051ca31451e83cc788cb1943245c0b716c2d4570ac1562a4540a714c1e83c8780ce198328640bc1702d8590b015c2b0550680cc1903005c0b41101f03c0740d81a03204c0880f),(recBits% 11 0x68750da1342283d055a8b45682ac554aa55429852ca554a28950ea14f19e23c25acb51682ae558aa95429051ca30f41e63c8788cc196328648b816c2d4570ad1562a4540a60f61e83c8780d019c330650bc1742d0590b015c2b05506c0cc190310600bc1702d0440840f81e03806c0d0190260480800f),(recBits% 11 0xd0da1742a84d08a0d41569ad25a0aad552a952ca554428750ca14f21e33c45b0b596a2b0558aa14828e5147a0f31e23c0660ca1922e05b0b51682b8568ac1562a8548a814e2943e07b0f41e4330650c81782e85c0b61682c8570ac1541b0350680cc1883005c0880f81e03a06c0d01902604808810),(recBits% 11 0xd0ea1942e85509a0f4196a2d35a4b41562ab554aa55429752ca514428750c790f19e02d65a4b41572aa550a494828c3d0798f0198328648c816e2d85a8ae15a2b0558aa1522a0538a60f81ec3d0780ce1983205d0b81682c85706c0d41a0330620c01702103e0780e01b03404c09011)]
theorem table146_0 : correct roots z146.1 d146_0 k146_0 = true := by decide +kernel
theorem single146_0 : fast roots z146.1 z146.2 d146_0 k146_0 1 = true := by decide +kernel
def q146_0 := quick z146.1 z146.2 d146_0 k146_0 2
theorem step146_0_0 : (pairRows.take 40).all q146_0 = true := by decide +kernel
theorem step146_0_1 : ((pairRows.drop 40).take 40).all q146_0 = true := by decide +kernel
theorem step146_0_2 : (((pairRows.drop 40).drop 40).take 40).all q146_0 = true := by decide +kernel
theorem step146_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q146_0 = true := by decide +kernel
theorem double146_0 : fast roots z146.1 z146.2 d146_0 k146_0 2 = true := by
  change pairRows.all q146_0 = true
  apply joinRows 40 step146_0_0
  apply joinRows 40 step146_0_1
  apply joinRows 40 step146_0_2
  exact step146_0_3
theorem checked146_0 : check roots z146.1 z146.2 d146_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table146_0 single146_0 double146_0
theorem pass146 : certify roots z146.1 z146.2 d146_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked146_0,Bool.and_self]
  · decide +kernel
theorem ready146 : ready (base roots) (OddTwo.Small.colour z146.1) z146.2 := word lab tri pass146
def z147 : ℕ × Shade := ((recBits% 11 0x741680a850c202b09610905112124228410398324448490112220410608c01242444508610a210310610a6128248480560981201902a0500700d), 7)
def d147_0 : Data := ⟨![[(2, 0), (5, 2), (1, 5), (3, 3), (7, 1)], [(6, 2), (8, 6), (5, 1), (2, 4), (4, 5)], [(7, 6), (4, 1), (8, 8), (6, 0), (0, 4)], [(1, 1), (7, 0), (3, 2), (8, 3), (6, 6)]], ![[[6], [40], [6, 136]], [[36], [68], [36, 144]], [[17], [65], [129]], [[258], [24, 258]]]⟩
def k147_0 : Cache := ![(recBits% 11 0xd0ea1b42e84d08a0f41569ad25a0aa954aa852ea594aa8850ea19429e43c6788f016c2d45a4b41582ae554a414728c5147a0f21e0330650b816e2d8570ad1542a4540a714a1f03d0790f01a0338660ca1782e85b0b41642c0570ac0d8198320620b8168220420740d81a0260480800f),(recBits% 11 0xd0ea1b43285509a1141d69ad25a2ab1552a9550a614b295528a254428750ca14f21e33c25b0b596a2d2558aa949290518798f11e0330658c91902e05a0ae1562a8548a814c2943d87a0f0198328640ba1702d85a0b015c2b05506c0d41a0330640c01782e05a0881001f03a06c0d0190260480880f),(recBits% 11 0x343a85d0aa1141a82ad45a6b4955aaa552a614ba9652aa21431e43c2780b616a2d25a0ac1562aa550a39451e83cc790f0198328648c81702dc5b0b515a2b0558aa15029c530a50f81ec3d0680ce1902f05d0b81682b85506c0d4198320600bc1702d0440841001f03c0700d81a03204808810),(recBits% 11 0x68750ca1341a82ad45a6b41562ab550a614ba96528a254428750a78cf11e13c05acb49682ae558aa95429051ca30f41e43c4780cc1963205b8b616a2d0570ad1582ac548a814e2985287b0f21e0340670cc1943205e0ba1702d8590b015c2a83606a0cc1883005c0b41102103e0740d81a03204808810)]
theorem table147_0 : correct roots z147.1 d147_0 k147_0 = true := by decide +kernel
theorem single147_0 : fast roots z147.1 z147.2 d147_0 k147_0 1 = true := by decide +kernel
def q147_0 := quick z147.1 z147.2 d147_0 k147_0 2
theorem step147_0_0 : (pairRows.take 40).all q147_0 = true := by decide +kernel
theorem step147_0_1 : ((pairRows.drop 40).take 40).all q147_0 = true := by decide +kernel
theorem step147_0_2 : (((pairRows.drop 40).drop 40).take 40).all q147_0 = true := by decide +kernel
theorem step147_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q147_0 = true := by decide +kernel
theorem double147_0 : fast roots z147.1 z147.2 d147_0 k147_0 2 = true := by
  change pairRows.all q147_0 = true
  apply joinRows 40 step147_0_0
  apply joinRows 40 step147_0_1
  apply joinRows 40 step147_0_2
  exact step147_0_3
theorem checked147_0 : check roots z147.1 z147.2 d147_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table147_0 single147_0 double147_0
theorem pass147 : certify roots z147.1 z147.2 d147_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked147_0,Bool.and_self]
  · decide +kernel
theorem ready147 : ready (base roots) (OddTwo.Small.colour z147.1) z147.2 := word lab tri pass147
def batch : Palette := [z144, z145, z146, z147]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready144
  · exact ready145
  · exact ready146
  · exact ready147
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B144

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y8.B148
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [194, 268, 336, 416]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z148 : ℕ × Shade := ((recBits% 11 0x1d03a021943186102e034056109050921140c815021823024888911020a30051891114220430620c214c25049090118220290480680a814), 2)
def d148_0 : Data := ⟨![[(4, 3), (6, 8), (5, 7), (8, 5), (7, 4)], [(2, 0), (6, 3), (8, 1), (7, 8), (3, 5)], [(7, 5), (4, 4), (1, 6), (0, 8), (3, 3)], [(5, 0), (8, 4), (1, 3), (2, 1), (6, 7)]], ![[], [[68], [136], [68, 258]], [[17], [24], [24, 129]], [[6], [6, 96]]]⟩
def k148_0 : Cache := ![(recBits% 11 0x68750ca1542683d06a0ab4d692d1556aa954aa852ea594aa94510a19429e43c6780b596a2d0560ab154292520a39451e83cc788cc1963205c0b716a2d0570ab1542a0530a50f81ec3d0790d019c3305e0ba16c2c8570ac0d81a8340660c81883005e0b81682104007c0f01d03806c0d0130240440800f),(recBits% 11 0x343a85d0aa13422835055a8b4968ad0554aa54c29652aa2543a8650a790f19e23c05acb51682ae558a494828e5147a0f31e23c0650c91902e05b8b616a2b4560ab1542a4540a714c2943d87a0f21e0340660ca1782e85c0b61682c0570ac1541a8340660c81802e05a0881082003e0740e01b02604808810),(recBits% 11 0x1a1d42e85509a0d4156a2d35a4aad552a9530a5d4aa8950ea18f21e33c2780b596a2d0560ab9562aa524a394628a3d0798f21e0328648c81702dc5b0b51682b8568ab15229c5287b0f01a0330640bc1742d0590ae0d41983205e0b8168220420780d81a03204c0800f),(recBits% 11 0x68750da1542684507a0ab5169ad25a2b41562ab554aa54c29652aa514428750ca14f19e23c25acb51682ac554aa14828e518a28f41e43c4660cb1943245c0b616a2b8568ab1522a05387c0f61e83c8780d0198328640ba16c2d0590b015c2b05506c0d4198320620bc1702d0440780e81a03204c09010)]
theorem table148_0 : correct roots z148.1 d148_0 k148_0 = true := by decide +kernel
theorem single148_0 : fast roots z148.1 z148.2 d148_0 k148_0 1 = true := by decide +kernel
def q148_0 := quick z148.1 z148.2 d148_0 k148_0 2
theorem step148_0_0 : (pairRows.take 40).all q148_0 = true := by decide +kernel
theorem step148_0_1 : ((pairRows.drop 40).take 40).all q148_0 = true := by decide +kernel
theorem step148_0_2 : (((pairRows.drop 40).drop 40).take 40).all q148_0 = true := by decide +kernel
theorem step148_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q148_0 = true := by decide +kernel
theorem double148_0 : fast roots z148.1 z148.2 d148_0 k148_0 2 = true := by
  change pairRows.all q148_0 = true
  apply joinRows 40 step148_0_0
  apply joinRows 40 step148_0_1
  apply joinRows 40 step148_0_2
  exact step148_0_3
theorem checked148_0 : check roots z148.1 z148.2 d148_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table148_0 single148_0 double148_0
theorem pass148 : certify roots z148.1 z148.2 d148_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked148_0,Bool.and_self]
  · decide +kernel
theorem ready148 : ready (base roots) (OddTwo.Small.colour z148.1) z148.2 := word lab tri pass148
def batch : Palette := [z148]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact ready148
end EFL13M33Three.QuadNine.OddFour.Cells.Y8.B148
