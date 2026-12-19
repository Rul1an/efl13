module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y4.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [28, 224, 304, 321, 386]
theorem okBase : OddFour.Cells.Pilot4.fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 :=
  (OddFour.Cells.Pilot4.listedFast (r:=roots) okBase).2

def pairRows : Layer := OddThree.OrbitRows.rows roots 2
theorem joinRows {ts : Layer} {q : Rep → Bool} (n : ℕ) (h : (ts.take n).all q = true)
    (tail : (ts.drop n).all q = true) : ts.all q = true := by
  rw [← List.take_append_drop n ts,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,tail⟩

def z12 : ℕ × Shade := ((recBits% 11 0x1c1341a82d0498108a1041370490d1122144084508206408504a0120224440858a21422484889010e1282404608a0a8128240340640a80c), 1)
def d12 : Data := ⟨![[(3, 8), (5, 2), (6, 0), (7, 6), (8, 4)], [(0, 4), (1, 3), (3, 2), (4, 7), (8, 0)], [(1, 7), (4, 4), (5, 5), (6, 2), (8, 6)], [(2, 4), (4, 2), (6, 6), (7, 0), (8, 3)]], ![[[40]], [[9], [10]], [[18]], [[80], [132], [17, 132]]]⟩
def k12 : Cache := ![(recBits% 11 0x34ae95529a2f45a8aad45a4b45562aa552a614b295528a2543a8650a650c99913205b0b59692b055caa95429c534a58cc1942e05b8b61682b8568aa1522a05385e0ba1702d85a0b215c2b05506a0d0198310600bc1702204007c0f01d03806c0c8130240440800f),(recBits% 11 0xd2ba534a28bd16a2b4516a2d25a2b41562a9550a614ba96528a254428750c650c91902d85acb49682b055cab1552a8538a694c294330658c91902e05b0b51682b4560aa1522a0538a60bc1702d0590ae1581b0350620c0110210400780e81c03404c09011),(recBits% 11 0x695d29a5145e8b515a28b5169ad25a0ab155aaa552a614ba9652aa5144a8850ca14ca1923205b0b51692d0560aa95429c530a58cb1923205c0b716a2b8568ab1522a0530a50bc1742c0570aa0d81a8340620c01782e05a0841001f03a06c0d01902604808810),(recBits% 11 0x1a574aa94d28a2f45a8aad45a4b41562aa552aa14b295512a1d43285326640b616b2d25a0ac1572aa538a694b294330658c91902e05b8b616a2b8560ab1542a4540a714c2942f05d0b81682c8580aa0d81a8340660c01782e05a0881081f03a0700d8130240440800f)]
theorem table12 : correct roots z12.1 d12 k12 = true := by decide +kernel
theorem single12 : fast roots z12.1 z12.2 d12 k12 1 = true := by decide +kernel
def q12 := quick z12.1 z12.2 d12 k12 2
theorem step12_0 : (pairRows.take 40).all q12 = true := by decide +kernel
theorem step12_1 : ((pairRows.drop 40).take 40).all q12 = true := by decide +kernel
theorem step12_2 : ((pairRows.drop 40).drop 40).all q12 = true := by decide +kernel
theorem double12 : fast roots z12.1 z12.2 d12 k12 2 = true := by
  change pairRows.all q12 = true
  apply joinRows 40 step12_0
  apply joinRows 40 step12_1
  exact step12_2

theorem tray12 : OddFour.Cells.check roots z12.1 z12.2 d12 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table12 single12 double12
theorem pass12 : certifyFull roots z12.1 z12.2 d12 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray12,by decide +kernel⟩
theorem ready12 : readyFull (base roots) (OddTwo.Small.colour z12.1) z12.2 := wordFull lab tri pass12
def z13 : ℕ × Shade := ((recBits% 11 0x382b04d079853066042182490d11220422818a092224244888910214420508a0124240450850e0124240460880a8148280360540a00c), 8)
def d13 : Data := ⟨![[(0, 7), (1, 2), (5, 1), (6, 3), (8, 0)], [(1, 0), (3, 4), (4, 6), (6, 1), (7, 3)], [(2, 0), (4, 4), (5, 6), (7, 1), (8, 5)], [(2, 6), (4, 0), (6, 4), (7, 7), (8, 3)]], ![[[3], [33]], [[18], [72], [18, 72]], [[36], [260], [36, 129]], [[68], [260], [18, 68]]]⟩
def k13 : Cache := ![(recBits% 11 0x1a574aa94517a2d4568a2d45a6b4968ad0558aad552a9550a614ba96528a254428750c650c91902d85a8b49682b0558aa94e298528660c91902e05b8b51682b8568aa1522a02f05c0b41642c0570ac0d81a8340600bc170220420800f01d03606809812),(recBits% 11 0x1a594ae95528a3145e8b5145a6b45682ab554aa14ba9652aa514428750a650c89902d85a0ac1562aa550a714c29632c650c81702dc5b0b51682b8568ac1522a0538a614a1742d8590b01582a83606a0d01883005e0881082003e0700d81a03204c08810),(recBits% 11 0x34ae95529a5145e8b2d45a4b41552a9550a614b295512a1d42994326648c816c2d65a4b41582ae558aa94d29852ca50cc196324640b716a2b8568aa1522a0530a50bc1742e05a0b015c2a83606a0d0198320620c01782e0440841001f03a0700d81a0260440800f),(recBits% 11 0x34ae95529a5145e8aad45a4b41562aa552aa14c29652aa254328532864cc816c2d65a4ac15529c534a594a196328648c81702dc5b0b515c2b4558aa1522a0538a614a1742e05a0b21602b85506c0d0198320620c01782d0440841001f03806c0d0130240440800f)]
theorem table13 : correct roots z13.1 d13 k13 = true := by decide +kernel
theorem single13 : fast roots z13.1 z13.2 d13 k13 1 = true := by decide +kernel
def q13 := quick z13.1 z13.2 d13 k13 2
theorem step13_0 : (pairRows.take 40).all q13 = true := by decide +kernel
theorem step13_1 : ((pairRows.drop 40).take 40).all q13 = true := by decide +kernel
theorem step13_2 : ((pairRows.drop 40).drop 40).all q13 = true := by decide +kernel
theorem double13 : fast roots z13.1 z13.2 d13 k13 2 = true := by
  change pairRows.all q13 = true
  apply joinRows 40 step13_0
  apply joinRows 40 step13_1
  exact step13_2

theorem tray13 : OddFour.Cells.check roots z13.1 z13.2 d13 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table13 single13 double13
theorem pass13 : certifyFull roots z13.1 z13.2 d13 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray13,by decide +kernel⟩
theorem ready13 : readyFull (base roots) (OddTwo.Small.colour z13.1) z13.2 := wordFull lab tri pass13
def z14 : ℕ × Shade := ((recBits% 11 0x382b04d06a0930a10c11820e052124148084908204286488909202242885088a112220428840e01242404608a0a81381b02c0540a00d), 0)
def d14 : Data := ⟨![[(1, 5), (4, 2), (6, 1), (7, 8), (8, 7)], [(1, 1), (2, 2), (3, 5), (5, 8), (7, 3)], [(2, 6), (4, 5), (5, 1), (7, 4), (8, 8)], [(0, 4), (3, 3), (5, 5), (6, 6), (8, 1)]], ![[[80], [144], [34, 80]], [[6], [132], [34, 132]], [[132]], [[33], [40], [40, 129]]]⟩
def k14 : Cache := ![(recBits% 11 0x695d2aa5145e8b515a28b49682ac554aa55429852ca5544a8650a650c816b2d25a0ac1572aa550a714d296330658ca1923205c0b716c2d45a0ad1582ac548a814e2985285e0ba1702c8580ae1541b0350680cc1882f05c0b41102003e0700d81a03204c09011),(recBits% 11 0xd2ca574a28bd16a28b4d692d15a0aad54aa852ea514428750c650c91913205b0b59692d0560ab9562a8538a694c296330648c81702d85a0ae1582ac538a614a1742e05b0b21602b8560aa0d81a8330620b8168220400740e01b03204c09011),(recBits% 11 0x1a574aa94d28a2f45a8aad45a4b41562aa552aa14c296512a1942993324640b616b2d45a4b41582ac554a714d29852ca50cc1963245c0b716a2b8568ab1542a4540a614a1782e85c0b41642c05706c0d0198320600bc1702d0420800f81d03806c0d0130240440800f),(recBits% 11 0x695d2aa5145e8b5145a8b4d692d15a0ab155aaa550a614ba95528a2143a86328648c89902d85a8b41582ac554a714c296528660c81702dc5a8b415c2b4558aa1522a02f05d0b81682c8570ac0d81a8340620c0178220420800f81e03a0700d81a02604808810)]
theorem table14 : correct roots z14.1 d14 k14 = true := by decide +kernel
theorem single14 : fast roots z14.1 z14.2 d14 k14 1 = true := by decide +kernel
def q14 := quick z14.1 z14.2 d14 k14 2
theorem step14_0 : (pairRows.take 40).all q14 = true := by decide +kernel
theorem step14_1 : ((pairRows.drop 40).take 40).all q14 = true := by decide +kernel
theorem step14_2 : ((pairRows.drop 40).drop 40).all q14 = true := by decide +kernel
theorem double14 : fast roots z14.1 z14.2 d14 k14 2 = true := by
  change pairRows.all q14 = true
  apply joinRows 40 step14_0
  apply joinRows 40 step14_1
  exact step14_2

theorem tray14 : OddFour.Cells.check roots z14.1 z14.2 d14 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table14 single14 double14
theorem pass14 : certifyFull roots z14.1 z14.2 d14 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray14,by decide +kernel⟩
theorem ready14 : readyFull (base roots) (OddTwo.Small.colour z14.1) z14.2 := wordFull lab tri pass14
def z15 : ℕ × Shade := ((recBits% 11 0x1c1741660422825045c138170090910a20422810a1910212420510a1122240430720e0128248450880a81482804e0680700c), 1)
def d15 : Data := ⟨![[(0, 7), (1, 2), (5, 5), (7, 6), (8, 0)], [(2, 8), (4, 2), (6, 5), (7, 0), (8, 7)], [(0, 6), (2, 7), (5, 2), (6, 4), (8, 5)], [(3, 2), (4, 0), (5, 8), (7, 5), (8, 3)]], ![[[3], [34], [3, 260]], [[80], [132]], [[33], [260], [33, 260]], [[136], [34, 136], [80, 136]]]⟩
def k15 : Cache := ![(recBits% 11 0x695d2aa534a28b515a28b51692d15a0ab1552a9550a614b294512a1d43194326648c89902d65a8b49682b055cab1552a8538a694c294330648c81702dc5a8b415a2a8548a814c1782e05a0b21602b85606c0d41a0310600bc170220420800f01c03606809812),(recBits% 11 0xd2ba554a694517a2d4556a2d25a0ab1552a9550a614b28950ea19429943265b0b49682b055caa94e29a52ca50cc196328648c81702dc5b0b515c2b0558aa1522a0538a614a1782e85c0b41642c0570aa0d41a0330640c41802f05c0881082003e0740d81a0260480800f),(recBits% 11 0xd2aa534a28bd165a8b4968ad0558aad552a9550a614ba94512a2143a86328648c89902d85a8b49682b0558aa14e29852ca50cc1963245c0b71682b8568ab1542a45305e0ba1702d8590b015c2b03606a0d0190310600bc170220400780e81c03604808810),(recBits% 11 0x695d2aa5345e8b515a28b51692d0554aa54c29652aa2543a8650a650c99902d85acb51582ae558aa95429a530a594a19832c648b716a2d0570ad1542a4540a614a1782e85c0b41602b85506c0d41a0330620c0170220420800f81e03a0700d8190260440800f)]
theorem table15 : correct roots z15.1 d15 k15 = true := by decide +kernel
theorem single15 : fast roots z15.1 z15.2 d15 k15 1 = true := by decide +kernel
def q15 := quick z15.1 z15.2 d15 k15 2
theorem step15_0 : (pairRows.take 40).all q15 = true := by decide +kernel
theorem step15_1 : ((pairRows.drop 40).take 40).all q15 = true := by decide +kernel
theorem step15_2 : ((pairRows.drop 40).drop 40).all q15 = true := by decide +kernel
theorem double15 : fast roots z15.1 z15.2 d15 k15 2 = true := by
  change pairRows.all q15 = true
  apply joinRows 40 step15_0
  apply joinRows 40 step15_1
  exact step15_2

theorem tray15 : OddFour.Cells.check roots z15.1 z15.2 d15 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table15 single15 double15
theorem pass15 : certifyFull roots z15.1 z15.2 d15 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray15,by decide +kernel⟩
theorem ready15 : readyFull (base roots) (OddTwo.Small.colour z15.1) z15.2 := wordFull lab tri pass15
def batch : Palette := [z12, z13, z14, z15]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready12
  · exact ready13
  · exact ready14
  · exact ready15
end EFL13M33Three.QuadNine.OddFive.Cells.Y4.B12
