module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Y2.B12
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

def z12 : ℕ × Shade := ((recBits% 11 0x3c0b80cc082504204c0880ca0921a324628c104a0540860ca0940244440510a01222404508910a1842504808c1142202804c0940d017), 3)
def d12_0 : Data := ⟨![[(5, 7), (4, 4), (6, 5), (8, 2), (7, 0)], [(4, 6), (0, 5), (7, 1), (6, 7), (8, 8)], [(8, 7), (2, 2), (0, 1), (1, 8), (5, 0)], [(7, 5), (3, 8), (2, 6), (6, 2), (1, 7)]], ![[[160], [160, 260]], [[17], [144]], [[5], [33], [5, 264]], [[130], [5, 130], [9, 130]]]⟩
def k12_0 : Cache := ![(recBits% 11 0x34aa94d28a314568a50ea1942e85509a0f41591b225a6b496828c516a294428750ca14f21e33c2650c99902d85acb41582ae554aa0cc1963245c0b716c2d4570ad1582ac548a714c1f03d0780ce1983205e0ba1682c8580ae0d81a8340660c81883005e0b8168220420800f01d03806c0d019),(recBits% 11 0xd2ba554a694517a2d45286d0ca1742a84507a0ac9191b21640b4d68a8e51aa2d45289510a14f11e13c0650c91912d85a8b49682b0554aa0cc196328640b816e2d85a8b415c2b4560ab1522a0538a50f81ec3d0790d019c330650bc1742e0590ae0d81a8330640c41802f0440841001f03c0700d819),(recBits% 11 0xd2ba554a68c517a2d43a8650ba1342283323644c85902d45a4b456828e518a2944a8850ca14f11e13c0650c9992322640b616b2d45a4b41582ae550658ca1923205b8b61682b0558aa1502943e07b0f41e0338660c81782e05b0b41642c05606c0cc190310600b8168220400780e819),(recBits% 11 0x69652ba554a28c517a2b4368650ba1542684507a0d41592323644c856a2d35a4a3145a89510a1d431e43c4780ca192322640b616a2d0560aa95419832c650b816e2d45a0ad1562a8548a714c2943e07a0f01a0338650c81742e05b0b015c2b05506a0d0190310600b41081f03c0740e019)]
theorem table12_0 : correct roots z12.1 d12_0 k12_0 = true := by decide +kernel
theorem single12_0 : fast roots z12.1 z12.2 d12_0 k12_0 1 = true := by decide +kernel
def q12_0 := quick z12.1 z12.2 d12_0 k12_0 2
theorem step12_0_0 : (pairRows.take 40).all q12_0 = true := by decide +kernel
theorem step12_0_1 : ((pairRows.drop 40).take 40).all q12_0 = true := by decide +kernel
theorem step12_0_2 : (((pairRows.drop 40).drop 40).take 40).all q12_0 = true := by decide +kernel
theorem step12_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q12_0 = true := by decide +kernel
theorem double12_0 : fast roots z12.1 z12.2 d12_0 k12_0 2 = true := by
  change pairRows.all q12_0 = true
  apply joinRows 40 step12_0_0
  apply joinRows 40 step12_0_1
  apply joinRows 40 step12_0_2
  exact step12_0_3
theorem checked12_0 : check roots z12.1 z12.2 d12_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table12_0 single12_0 double12_0
theorem pass12 : certify roots z12.1 z12.2 d12_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked12_0,Bool.and_self]
  · decide +kernel
theorem ready12 : ready (base roots) (OddTwo.Small.colour z12.1) z12.2 := word lab tri pass12
def z13 : ℕ × Shade := ((recBits% 11 0x1e03c02614c0847046052824808c918a0b40a604a191221c434860a01242444808610a188308600921181482804c0900c017), 0)
def d13_0 : Data := ⟨![[(1, 6), (3, 4), (4, 3), (6, 5), (8, 1)], [(7, 7), (4, 6), (6, 1), (5, 3), (1, 5)], [(2, 5), (8, 7), (0, 3), (3, 2), (6, 6)], [(5, 8), (0, 1), (7, 5), (8, 6), (2, 3)]], ![[[10], [258], [80, 258]], [[144], [10, 144]], [[9], [260], [33, 260]], [[5], [33]]]⟩
def k13_0 : Cache := ![(recBits% 11 0x1a574aa94517a2d4568a50da1942283d06a0ac9191b22640b4d68ad051ca354628b512a2143a8650a790f11e13c0650c89902d85a8b41582ac550658ca1902e05b8b616a2d0570ad1582ac548a814e2983e07b0f01a0338650c81782e85b0b21602a83606a0c41782d0420800f81d03806c0d019),(recBits% 11 0x69652ba554a694518a2f45a8ad14a1b43285d0aa1342283d06a0ac91913215a8b4d46a8c516a254428750c790f09e032864cc816c2d65a4b41582ae554aa0cc1923205c0b616a2b0558aa15229c5287c0f61e8340670cc1902e85c0b41642c0570aa0d0198320600bc1702d04207c0f01d03806c0d019),(recBits% 11 0xd2ca554a28c516a1d4368650aa1342282b24646c8990b205a8b4d692d15a0a3946a8c516a2944a8650a788f09e0326648c89902d45a4b41572ac554660ca1923205c0b716c2b8568ac1562a8540a614a1f03d0780d019c330650bc1702d85a0b21602b05506c0cc1903105c0881082003e0740e01a),(recBits% 11 0x1a594aa94d16a2b4528750ca1742a84d07a0ac9191b215a8b4d6828e51aa2d44a8850a790f19e23c2650c99923225b0b596a2d25a0ab9562aa550660cb1942dc5b0b515c2b4560ab15229c3e07b0f41e43c0670cc1943205e0ba1702d85a0b21602b85506a0d0198320620c0168210400780e01b)]
theorem table13_0 : correct roots z13.1 d13_0 k13_0 = true := by decide +kernel
theorem single13_0 : fast roots z13.1 z13.2 d13_0 k13_0 1 = true := by decide +kernel
def q13_0 := quick z13.1 z13.2 d13_0 k13_0 2
theorem step13_0_0 : (pairRows.take 40).all q13_0 = true := by decide +kernel
theorem step13_0_1 : ((pairRows.drop 40).take 40).all q13_0 = true := by decide +kernel
theorem step13_0_2 : (((pairRows.drop 40).drop 40).take 40).all q13_0 = true := by decide +kernel
theorem step13_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q13_0 = true := by decide +kernel
theorem double13_0 : fast roots z13.1 z13.2 d13_0 k13_0 2 = true := by
  change pairRows.all q13_0 = true
  apply joinRows 40 step13_0_0
  apply joinRows 40 step13_0_1
  apply joinRows 40 step13_0_2
  exact step13_0_3
theorem checked13_0 : check roots z13.1 z13.2 d13_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table13_0 single13_0 double13_0
theorem pass13 : certify roots z13.1 z13.2 d13_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked13_0,Bool.and_self]
  · decide +kernel
theorem ready13 : ready (base roots) (OddTwo.Small.colour z13.1) z13.2 := word lab tri pass13
def z14 : ℕ × Shade := ((recBits% 11 0x1e0130a60cc08450820940b80b0114128148682904205304504a01232244408710d142280480870c0144250460880a4130190300580a814), 3)
def d14_0 : Data := ⟨![[(4, 6), (8, 2), (0, 1), (6, 0), (1, 7)], [(5, 5), (7, 4), (2, 6), (3, 7), (4, 0)], [(0, 0), (1, 1), (6, 7), (5, 2), (8, 6)], [(6, 2), (3, 6), (8, 0), (2, 8), (7, 7)]], ![[], [[160], [24, 160]], [[34]], [[72]]]⟩
def k14_0 : Cache := ![(recBits% 11 0x69652ba554a28c517a2d45286d0ca1542684505648c8d913215a8b4d692d151aa3145a8a512a21429e43c4784f0194324644b616a2d25a0ac1562aa550660cb194324640b816e2d45a0ac1562a8548a814c2943e07b0f21a0338660ba1702d8590b01581a8340640c41802e05a0841001f03c0700d019),(recBits% 11 0xd2ca554a68c517a2943a86d0ca1742a84d08a0f41a82b24646b4d692d051ca3546289510a1d429e43c6788c9992322640b616a2d25a0ac1572aa330650c91702dc5a8ad1582ac548a814e2983d0790f019c328640ba1702d0580ae1581b0340660c81882f05a0881081f03c0740d019),(recBits% 11 0x695d2aa534a28bd16a2b45286d0ca1542283d06644c85902d45a6b4968ad051ca354628a512a1d431e43c2780ca193322640b616b2d25a0ac1572aa550660ca1923205c0b61682b8560a914e2983e07b0f41e0340660ca1902f05d0b81682c8580ae1581b0340640c41802f05c0881082003c0740e01a),(recBits% 11 0x69652ba514628ad14a1d42e85509a1141a82b23644c81692d15a0a354628b514a2143a863c878cf11e132864cc91912d85a8ac1562aa330658ca1902e05b0b51682b8568ab1542a4538a614a1f03d87a0f01a0330650bc1742e05b0b41642c0570ac1541b0350680c41802f05a0881001f03c06c0d019)]
theorem table14_0 : correct roots z14.1 d14_0 k14_0 = true := by decide +kernel
theorem single14_0 : fast roots z14.1 z14.2 d14_0 k14_0 1 = true := by decide +kernel
def q14_0 := quick z14.1 z14.2 d14_0 k14_0 2
theorem step14_0_0 : (pairRows.take 40).all q14_0 = true := by decide +kernel
theorem step14_0_1 : ((pairRows.drop 40).take 40).all q14_0 = true := by decide +kernel
theorem step14_0_2 : (((pairRows.drop 40).drop 40).take 40).all q14_0 = true := by decide +kernel
theorem step14_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q14_0 = true := by decide +kernel
theorem double14_0 : fast roots z14.1 z14.2 d14_0 k14_0 2 = true := by
  change pairRows.all q14_0 = true
  apply joinRows 40 step14_0_0
  apply joinRows 40 step14_0_1
  apply joinRows 40 step14_0_2
  exact step14_0_3
theorem checked14_0 : check roots z14.1 z14.2 d14_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table14_0 single14_0 double14_0
theorem pass14 : certify roots z14.1 z14.2 d14_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked14_0,Bool.and_self]
  · decide +kernel
theorem ready14 : ready (base roots) (OddTwo.Small.colour z14.1) z14.2 := word lab tri pass14
def z15 : ℕ × Shade := ((recBits% 11 0x3c0660cc084102e03405504a0521a324628c105208408508a012224244c870a1124240440870c41482884a092120228260480640a814), 2)
def d15_0 : Data := ⟨![[(3, 3), (4, 0), (7, 4), (5, 7), (8, 5)], [(7, 0), (6, 3), (1, 6), (4, 1), (8, 7)], [(8, 4), (2, 1), (6, 7), (7, 3), (0, 0)], [(6, 1), (3, 8), (0, 7), (5, 4), (1, 3)]], ![[[24], [24, 36]], [[18], [18, 96]], [[5], [129], [260]], [[33], [34], [9, 34]]]⟩
def k15_0 : Cache := ![(recBits% 11 0x1a574aa94d17a2d45286d0ca1742a84507a0d41592321640b5169ad051aa2d45289510a19429e43c4780c99923205b0b596a2d2560ab9562aa550660ca1922d85a8b415c2b0558aa15229c530a50f81ec340670cc1902f05c0b41642c0570aa0d81a8340600bc170220420800f81e03a0700d81a),(recBits% 11 0x1a554a694517a2d45686d0ba1542283505648c8d90ad45a4b454728d516a2543a863c878cf1194324640b616b2d0560ab9562a8330658ca1923205c0b716c2d45a0ae1562a8548a814e2985287c0f41e43c0680ca1902d85a0b215c2b05506c0d4198310600bc1702d0440840f81e03a0700d819),(recBits% 11 0x34b295d2aa2f45a8750da1942e84507a0cc9191321640b51692d15a0a394628b514a1d429e33c2780ca193322640b616b2d25a0ac1572a8330658ca1923205c0b716c2d0570ad1582a8540a714c2943e07b0f41e4340670cc1902f05d0b61682c0570ac1541a8340660c81802f05c0b4110210400780d819),(recBits% 11 0x69652ba554628bd16a2b45286d0ca1542684506a0ac9191321640b5169ad25a0a354628b514a25442863c8788f0994326648c896c2d65a8ac1572ac330650c81702d85a8b41582ac548a50f81e83c0680ce198328640ba16c2d0590b01582a8350680c81883005a0841001f03c0700d019)]
theorem table15_0 : correct roots z15.1 d15_0 k15_0 = true := by decide +kernel
theorem single15_0 : fast roots z15.1 z15.2 d15_0 k15_0 1 = true := by decide +kernel
def q15_0 := quick z15.1 z15.2 d15_0 k15_0 2
theorem step15_0_0 : (pairRows.take 40).all q15_0 = true := by decide +kernel
theorem step15_0_1 : ((pairRows.drop 40).take 40).all q15_0 = true := by decide +kernel
theorem step15_0_2 : (((pairRows.drop 40).drop 40).take 40).all q15_0 = true := by decide +kernel
theorem step15_0_3 : (((pairRows.drop 40).drop 40).drop 40).all q15_0 = true := by decide +kernel
theorem double15_0 : fast roots z15.1 z15.2 d15_0 k15_0 2 = true := by
  change pairRows.all q15_0 = true
  apply joinRows 40 step15_0_0
  apply joinRows 40 step15_0_1
  apply joinRows 40 step15_0_2
  exact step15_0_3
theorem checked15_0 : check roots z15.1 z15.2 d15_0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table15_0 single15_0 double15_0
theorem pass15 : certify roots z15.1 z15.2 d15_0 [] = true := by
  unfold certify
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_cons,List.all_nil,checked15_0,Bool.and_self]
  · decide +kernel
theorem ready15 : ready (base roots) (OddTwo.Small.colour z15.1) z15.2 := word lab tri pass15
def batch : Palette := [z12, z13, z14, z15]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ready12
  · exact ready13
  · exact ready14
  · exact ready15
end EFL13M33Three.QuadNine.OddFour.Cells.Y2.B12
