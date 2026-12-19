module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y2.B8
open Finset LL NineRows BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [67, 140, 304, 448]
theorem goodBase : Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (Pilot4.listedFast goodBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (Pilot4.listedFast goodBase).2

open OddThree.OrbitRows (rows)
def pairRows : Layer := rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z8 : ℕ × Shade := ((recBits% 11 0x3c0b80cc38450460840a81101a02c04504a0540240412815021812825009112022443050092120224440860c21482885008c1141502905009c0d815), 2)
def d8_0 : Data := ⟨![[(6, 0), (4, 5), (8, 1), (1, 6), (7, 8)], [(6, 7), (0, 0), (7, 4), (2, 1), (3, 6)], [(3, 3), (5, 0), (7, 5), (4, 4), (2, 6)], [(5, 6), (1, 4), (6, 8), (0, 5), (8, 0)]], ![[[18], [144], [258]], [[68], [9, 68], [17, 68]], [[36], [36, 80], [36, 264]], [[33], [258]]]⟩
def k8_0 : Cache := ![(recBits% 11 0x34b295d29a514628bd15a2943a85509a1141a82b23644c85902d35a0a3145a8a510a1d432853c878cf11e132864cc916c2d65a8ac1572ac554660cb1923205c0b716c2d0570ac1562a8548a814e2985287c0f61e83c0680ce1983205e0b81642b85506c0d0198320600bc1702d04007c0f01d03806c0d019),(recBits% 11 0x34ae94d28a3145a8ad14a1d4368650ba1542684507648c8d90ad45a2b414728d516a2944a8850a790f19e23c2650c99923225acb51692b0554650c91902e05b0b51682b8568ac1562a8548a814a1ec3d0790f01a0330650bc1742e05a0b015c2a8350680cc1802f05a0881001f03c0740d819),(recBits% 11 0x1a594aa94d17a2d4568750da1742a84d08a0f41a82b24646c816a2d15a0a3946a8b514a25442863c878cf11e0328648c896c2d65a4ab1552a8330658ca16e2d0570ad1582a4538a50f81e83c8660ca1902f05c0b415c2b05506c0d41a0330620c01782e0420800f81e03806c0d019),(recBits% 11 0x1a574aa94517a2d4568a50ca1541e83505648c8d913215a8b4d692d15a0a3946a8c514a2543a8650a790f19e132864cc89902d85a4b41582ae550660cb1943245c0b616a2b8568ac15229c3e07b0f41e43c0680ce198328640ba1702d0590ae1581b0350680c81882e05a0881081e03a06c0d019)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x781700985306604218410460440650490d18205302504a011321c434510a0112220420620c2148248460880a81381a0320600a814), 2)
def d9_0 : Data := ⟨![[(6, 7), (4, 1), (0, 0), (7, 3), (2, 6)], [(6, 1), (3, 7), (1, 5), (8, 8), (7, 6)], [(8, 0), (0, 7), (6, 4), (1, 8), (5, 6)], [(4, 0), (5, 8), (7, 7), (2, 5), (8, 6)]], ![[[5], [80], [36, 80]], [[258], [24, 258]], [[257], [34, 257]], [[36], [144]]]⟩
def k9_0 : Cache := ![(recBits% 11 0x34b295529a5145e8b515a2943a86d0ca1542684506a0ac9191321640b51692d051ca2d4528950ca14f21e33c4784ca1922d85acb49572ac554660cb194324640b716a2d0570ac1562a8548a814a1ec3d0780ce1983205e0ba1702d0590b01541b0350680cc190310600b81682104007c0d019),(recBits% 11 0x34b295528a3145a8ad14a1d42e84d07a0d41591b22642c81692d15a0a3545a8a510a1d432853c878cf11e132864cc91912d85acb51582ac554660cb1902e05b8b616a2d0570ad1562a8548a814e2983d87a0f01a0338660ca1902f05d0b61682c8580ac1541b0350640c41782d0440840f01d03806c0d019),(recBits% 11 0x69652ba554a68c517a2d4568750ca1742684323642c816a2d25a2b414728c516a254428750a78cf09e032864cc89902d85acb49582aa550658ca1923205b8b616a2b0558aa15029c5287b0f41e43c0680ce1943205e0b816c2d0590b015c2a8360660c81882f05a0881001e03a0700d819),(recBits% 11 0x1a574aa94d28a2d4568a50da1942e85508a0f41a82b24646c816a2d351ca3545a89510a19429e43c6788f0194326648c896c2d65a8b49582ac550660ca1902e05b0ae15a2b0550a915029c5287b0f41e4340660ca1782e85c0b61642b85606c0d41a0330640c41802f05a0880f81e03a06c0d019)]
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
def z10 : ℕ × Shade := ((recBits% 11 0xf039853021041281290920a404628c1052053045048810e21a430510a11402444408610a18830849090110158260480680c817), 0)
def d10_0 : Data := ⟨![[(8, 6), (7, 5), (4, 4), (6, 3), (5, 8)], [(6, 5), (7, 1), (8, 3), (0, 4), (2, 7)], [(6, 6), (3, 2), (1, 5), (0, 3), (8, 7)], [(3, 4), (7, 6), (4, 8), (2, 5), (5, 3)]], ![[[96]], [[68], [260]], [[9], [258], [33, 258]], [[24], [24, 36]]]⟩
def k10_0 : Cache := ![(recBits% 11 0x69652ba554a68c517a2b43a86d0ca1742684507a0cc8d913205a8b4d6828e51aa2944a8850ea14f09e0328644c816c2d45a4b41582ac554aa0cb194324640b716c2d45a0ad1582ac550a814e2983e07b0f21a0338650c81782d85a0b21602b05506a0d0198320620c01782d0440841001f03806c0d019),(recBits% 11 0xd2ca574a28ad14a1d43685d0aa1341a82b24646c89902d35a4b414728c514a2543a853c8788f0994326648c896c2d65a8b49572ac32c650c91902dc5b0b51682b8568ac1542a4538a614a1f03d87a0f21e0338660ca1902f05d0b61682c8570aa0d81a8340660c81882f05c0841001f03c06c0d019),(recBits% 11 0x34ae95528a2f45a8ad14a1b42a83d06a0ac9191b22642c8169ad25a2b414728d516a2944a8750a790f19e23c2650c99922d85acb51582ae558aa8cb1943205c0b716c2d0570ad1562a8548a714c1f03d87a0d019c330650c81782d85a0b215c2b05506c0d41903105a0881081f03a06c0d019),(recBits% 11 0x69652ba554a68c516a2b43a86d0ca1742a84d08a0f41a82b23644c816a2d35a0a3946a8c512a2143a853c6788f0994326644c816c2d65a8b49582ac554aa0cb1943245b0b51682b4560ab1542a0538a50f81ec340650c81742d85a0b21602b05506c0d41983105e0b81102003c0740d019)]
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
def z11 : ℕ × Shade := ((recBits% 11 0xf02e0330a6042184104e05409811011412815009052023241281902183284504a011021a4305088810c1802884a056098128240340600b015), 1)
def d11_0 : Data := ⟨![[(0, 8), (8, 0), (6, 2), (5, 3), (1, 6)], [(6, 4), (5, 6), (7, 8), (1, 0), (2, 3)], [(8, 2), (7, 0), (2, 7), (4, 6), (3, 5)], [(0, 2), (4, 8), (3, 6), (6, 5), (8, 4)]], ![[[96], [96, 258]], [[36], [96], [6, 96]], [[20], [20, 72], [20, 129]], []]⟩
def k11_0 : Cache := ![(recBits% 11 0x69652aa514628bd16a1b43285509a1141d92322642c816a2d25a2b4146a8b514a254428750c790f0994326644c816c2d65a0ac1572aa550660c91902e05b0b41582ac550a914e2983e07b0f41e43c0680ce1943205d0b816c2d0590b015c1a8340660c41802f05c0841001f03c0700d81a),(recBits% 11 0x34ae95529a5145e8ad14a1d43285d0aa1342283d06a0ac9191b205a6b456828e516a2944a8850ca14f21e332864cc91912d85a8b49572ac554660cb1943205b0b415c2b0550a915029c3e07b0f41e43c0670cc1943205e0b816c2c8570ac1541b0330640c41802f05c0b41001f03c0700d819),(recBits% 11 0xd2ba554a68c517a2b43a86d0ba1342283d06648c8d902d45a4b414728d518a2143a853c878cf11e13c0650c89902d65a8b41582ae554aa0cb1943245c0b71682b8568ac1562a8548a814e2985287a0f21e0340650bc1702d85a0b215c2a8350680cc1903005c0b41081f03c0740d019),(recBits% 11 0x34ae94d28a2f45a8a50da1942e85508a0f41992323644c85902d45a6b496828e51aa3145a8950ea18f21e23c0650c91902d85a4b41582ac554aa0cc1963245c0b716c2d45a0ae15a2b0558aa15029c5307c0f61e0340670cc1742e05a0b21602b83606a0c81883005c0881001f03c0740e01a)]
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
end EFL13M33Three.QuadNine.OddFour.Cells.Y2.B8
