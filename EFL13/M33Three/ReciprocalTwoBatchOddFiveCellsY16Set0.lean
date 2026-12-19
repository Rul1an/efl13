module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y16.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 274, 292, 321]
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

def z0 : ℕ × Shade := ((recBits% 11 0x700d049251262442284308191321584b056021242081cc118028442884908146228448851081842905108c1101883005006c0a80e), 4)
def d0 : Data := ⟨![[(2, 7), (4, 0), (5, 2), (7, 3), (8, 8)], [(0, 6), (1, 5), (6, 8), (7, 1), (8, 0)], [(1, 2), (2, 1), (4, 8), (5, 0), (8, 5)], [(0, 7), (3, 5), (5, 1), (6, 2), (8, 6)]], ![[[384], [20, 384], [68, 384]], [[129], [130]], [[6], [6, 96]], [[96], [264], [96, 264]]]⟩
def k0 : Cache := ![(recBits% 11 0x1f03e0295d2aa52a614b29551ca314528750ca14f21e33c2780ca193324640ac1572ac538a694c29632c648c815c2b4558aa1522985287c0f61e0340670cc1642c0570aa1001f03d06c0d41a0330640c41802f05a0841001f03a0700d0130240440800f),(recBits% 11 0x3e0bc0f80a574aa94d28530a594a28c514a25431e43c6780ca193322640ab9552a8538a694a19832c648c815c2b4560a915029c5307c0f61e83c8780d019c330650b21602b84007e0f81e83c06c0d01903005e0b81102103c0740e01b03404c09011),(recBits% 11 0x7c1f82f034ae95529a50a5d4b29451ca3145a89510a19429e23c2780ca193322640ac1562a8538a694c296330648c815c2b0558a914e2985287c0f61e4340670c81602b0550800fc1f03c06c0d41a03105e0b8168220420740e01b02604808810),(recBits% 11 0x1f05e07c052ba54a614ba96528a3946a8c516a2944a8850ea18f21e0328648c89902b0558aa95429c530a58cc196320568ab1542a4540a60f81e83c0670cc194320590b015c2003f07c0f01b0350640c41802f0440841001f03c0740d81a02604808810)]
theorem table0 : correct roots z0.1 d0 k0 = true := by decide +kernel
theorem single0 : fast roots z0.1 z0.2 d0 k0 1 = true := by decide +kernel
def q0 := quick z0.1 z0.2 d0 k0 2
theorem step0_0 : (pairRows.take 40).all q0 = true := by decide +kernel
theorem step0_1 : ((pairRows.drop 40).take 40).all q0 = true := by decide +kernel
theorem step0_2 : ((pairRows.drop 40).drop 40).all q0 = true := by decide +kernel
theorem double0 : fast roots z0.1 z0.2 d0 k0 2 = true := by
  change pairRows.all q0 = true
  apply joinRows 40 step0_0
  apply joinRows 40 step0_1
  exact step0_2

theorem tray0 : OddFour.Cells.check roots z0.1 z0.2 d0 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table0 single0 double0
theorem pass0 : certifyFull roots z0.1 z0.2 d0 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray0,by decide +kernel⟩
theorem ready0 : readyFull (base roots) (OddTwo.Small.colour z0.1) z0.2 := wordFull lab tri pass0
def z1 : ℕ × Shade := ((recBits% 11 0x1c074168244984508610320584b050920a41282103204304600a1911214284440870a4140220310600ac1301a0320580a814), 8)
def d1 : Data := ⟨![[(1, 5), (4, 3), (5, 7), (6, 6), (8, 1)], [(0, 2), (4, 7), (6, 0), (7, 3), (8, 5)], [(0, 6), (4, 4), (5, 3), (6, 7), (7, 2)], [(2, 1), (3, 5), (5, 4), (7, 0), (8, 6)]], ![[[34], [96], [17, 96]], [[129], [24, 129]], [], [[132], [132, 264]]]⟩
def k1 : Cache := ![(recBits% 11 0x3e0fc1781f014ae94d28530a5d4b295528a3946a8b512a2143a863c8784ca192320560ab1552a8538a614b19832c648c815a2ac548a814c2943e07b0f41e0340670cc1602b8550800fc1f03c06c0d41a0330620c01782e05a0881001f03a0700d01902604808810),(recBits% 11 0x7c1781f014ae95528530a594aa9451ca314528750c78cf09e032864cc81582ae554a714d296528660cb194324570ad1582ac550a915029c5307c0f61e0338660c81642c0570800f81e83c06c0d41a0330640c41802f05c0881082003e0780e81c03604c09010),(recBits% 11 0xf83f05e07c052ca554a69429752ca514628b514a2143a863c8784f0194324640ab1552a8538a614a196324640ae15a2ac550a91502983e07b0f41e0340670cc1902c8580ae1001f83d0780d81a8340660c81883005e0881082003e0740d81a02604808810),(recBits% 11 0x1f05e07c052ba554a14c29551ca3145a8a512a1d429e43c6780ca193324644c81582ae558aa94e29a52ca50cc196320570ad1562a4540a614a1f03d0780d019c330590b015c2b04007e0f81b0350680c81883005a0841001f03a0700d81a0260440800f)]
theorem table1 : correct roots z1.1 d1 k1 = true := by decide +kernel
theorem single1 : fast roots z1.1 z1.2 d1 k1 1 = true := by decide +kernel
def q1 := quick z1.1 z1.2 d1 k1 2
theorem step1_0 : (pairRows.take 40).all q1 = true := by decide +kernel
theorem step1_1 : ((pairRows.drop 40).take 40).all q1 = true := by decide +kernel
theorem step1_2 : ((pairRows.drop 40).drop 40).all q1 = true := by decide +kernel
theorem double1 : fast roots z1.1 z1.2 d1 k1 2 = true := by
  change pairRows.all q1 = true
  apply joinRows 40 step1_0
  apply joinRows 40 step1_1
  exact step1_2

theorem tray1 : OddFour.Cells.check roots z1.1 z1.2 d1 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table1 single1 double1
theorem pass1 : certifyFull roots z1.1 z1.2 d1 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray1,by decide +kernel⟩
theorem ready1 : readyFull (base roots) (OddTwo.Small.colour z1.1) z1.2 := wordFull lab tri pass1
def z2 : ℕ × Shade := ((recBits% 11 0x1c0141a4949192112a24c21840b05092094108190218230250c8890a21028850085108188308600880c0150270360580a80d), 1)
def d2 : Data := ⟨![[(0, 0), (1, 7), (2, 3), (4, 4), (8, 5)], [(3, 6), (4, 3), (5, 4), (7, 7), (8, 8)], [(3, 2), (4, 5), (6, 7), (7, 8), (8, 0)], [(0, 7), (2, 5), (5, 8), (7, 6), (8, 2)]], ![[[20], [20, 66]], [[24], [264], [132, 264]], [[24], [80], [80, 264]], [[5], [129]]]⟩
def k2 : Cache := ![(recBits% 11 0x7c1f82f03e0295d29a50a614aa9451ca354528850ea18f21e33c4784f0194324644c81582ae554aa14d298528658ca192320570ad1582a4540a60f81e83c0680ca1642b8560800fc1e83c06c0d0190310600bc170220420780e81c03404c09011),(recBits% 11 0x7c1781f014ae9529852aa514728c514a2543a8650a790f19e1326648c81582ae558aa95429c534a614b294330658c915c2b4558aa1522a05287c0f41a0338660c81642c0570aa1001f83e07a0d81a8330600bc1702104007c0f01d03806c0d0130240440800f),(recBits% 11 0x7c1781f014ae95529530a594aa9451ca3145a8a512a1d429e43c6784f0194320560ab95529c534a50cc196328568ac1562a8548a814e2985287c0f619c330640b21602b8550800fc1f03d06c0d41a0330620bc1702204007c0f01d03806c0d01902604808810),(recBits% 11 0x1f05e07c052ba554a69429852ca514728c516a2944a873c8784f0194326644c81572ac550a714d298528660cb1902b8568ab1542a4540a60f81ec3d0790d019c330640b21602b8560800fc1f03c06c0d41a0330640c41802e0440840f01d03604808810)]
theorem table2 : correct roots z2.1 d2 k2 = true := by decide +kernel
theorem single2 : fast roots z2.1 z2.2 d2 k2 1 = true := by decide +kernel
def q2 := quick z2.1 z2.2 d2 k2 2
theorem step2_0 : (pairRows.take 40).all q2 = true := by decide +kernel
theorem step2_1 : ((pairRows.drop 40).take 40).all q2 = true := by decide +kernel
theorem step2_2 : ((pairRows.drop 40).drop 40).all q2 = true := by decide +kernel
theorem double2 : fast roots z2.1 z2.2 d2 k2 2 = true := by
  change pairRows.all q2 = true
  apply joinRows 40 step2_0
  apply joinRows 40 step2_1
  exact step2_2

theorem tray2 : OddFour.Cells.check roots z2.1 z2.2 d2 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table2 single2 double2
theorem pass2 : certifyFull roots z2.1 z2.2 d2 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray2,by decide +kernel⟩
theorem ready2 : readyFull (base roots) (OddTwo.Small.colour z2.1) z2.2 := wordFull lab tri pass2
def z3 : ℕ × Shade := ((recBits% 11 0x380b00e00a0d41248c48843081912c3422841032053026008990911422443085108188308600a4144228440600a8140250340640c00e), 0)
def d3 : Data := ⟨![[(0, 1), (1, 8), (4, 4), (5, 5), (8, 6)], [(1, 3), (3, 8), (5, 4), (6, 1), (7, 2)], [(0, 8), (2, 5), (4, 2), (6, 6), (8, 4)], [(2, 4), (5, 1), (6, 7), (7, 5), (8, 8)]], ![[[3], [34], [17, 34]], [[66], [96], [9, 96]], [[20], [68], [3, 20]], [[68], [384], [12, 384]]]⟩
def k3 : Cache := ![(recBits% 11 0x1f07e0bc0f80a574aa94d28530a5d4b295528a3946a8c514a2143a863c8788f09e032864cc89902b055cab15429c534a614a198328648c81582a8548a714c1f03d8790f019c328640b21602b04007e0f81e8360680c81883005e0b8110210400780e81c03606809812),(recBits% 11 0x1f07e0bc0f80a594ae9529752ca5546a8c516a2143a8650a790f0994324644c81582ac550a614b19832c640ae15a2ac548a814c2943e07b0f41e0340670cc194320590b015c2b04007c0f01b0350680c01782d0440841001f03a0700d81a03204c09010),(recBits% 11 0x3e0fc1781f014ae95529a50a614ba96528a3946a8c516a2944a8750c790f11e13c0650c89902b0558a714b294330658ca192320570ac1562a8548a814e2983e07b0f21e0340640b21602b04007e0f81e03606a0d0190310600b8110210400780e81c03604808810),(recBits% 11 0xf81f014ae95529a50a614b29551ca3145a8a512a1d432853c878cf0194326644c81572aa538a694b294330658ca1902b8568ac1542a4540a50f81ec3c8780d019c330650b21602b8560aa1001f83e06c0d0198320620c01782e05a0881081f03a0700d81a02604808810)]
theorem table3 : correct roots z3.1 d3 k3 = true := by decide +kernel
theorem single3 : fast roots z3.1 z3.2 d3 k3 1 = true := by decide +kernel
def q3 := quick z3.1 z3.2 d3 k3 2
theorem step3_0 : (pairRows.take 40).all q3 = true := by decide +kernel
theorem step3_1 : ((pairRows.drop 40).take 40).all q3 = true := by decide +kernel
theorem step3_2 : ((pairRows.drop 40).drop 40).all q3 = true := by decide +kernel
theorem double3 : fast roots z3.1 z3.2 d3 k3 2 = true := by
  change pairRows.all q3 = true
  apply joinRows 40 step3_0
  apply joinRows 40 step3_1
  exact step3_2

theorem tray3 : OddFour.Cells.check roots z3.1 z3.2 d3 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table3 single3 double3
theorem pass3 : certifyFull roots z3.1 z3.2 d3 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray3,by decide +kernel⟩
theorem ready3 : readyFull (base roots) (OddTwo.Small.colour z3.1) z3.2 := wordFull lab tri pass3
def batch : Palette := [z0, z1, z2, z3]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
end EFL13M33Three.QuadNine.OddFive.Cells.Y16.B0


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y16.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 274, 292, 321]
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

def z4 : ℕ × Shade := ((recBits% 11 0x1c038028350492112a10b22642c81612c1414821029822824488890b1462284488810a210300520a21401883004c0640b80c), 4)
def d4 : Data := ⟨![[(1, 3), (3, 5), (5, 2), (6, 0), (8, 6)], [(1, 6), (4, 3), (5, 0), (7, 1), (8, 8)], [(0, 7), (4, 5), (6, 1), (7, 8), (8, 0)], [(2, 5), (3, 6), (4, 8), (6, 3), (8, 7)]], ![[[10], [264], [66, 264]], [[384], [10, 384], [34, 384]], [[17], [17, 66]], [[12], [20], [68]]]⟩
def k4 : Cache := ![(recBits% 11 0x3e0fc1781a574a14c29652aa514728d518a254428650a790f09e0328644c81562aa550a714c296330658c815c2b4558a91502983e07b0f41e0340670cc194320590ae1582a84007e0f81b0340620c01782d0440840f81d03806c0d01902604808810),(recBits% 11 0xf82f014ae95529a50a614aa9451ca3145a8950ea19429e43c6784f0194326648c81582ae558aa94d29852c658c91902b8568ab1522a05287c0f41e0340670cc1902c8580aa1001f83e0780d81a8330620c01782e05a0881082003e0700d81a03204c08810),(recBits% 11 0x7c1781f014ae95529a50a594aa9451ca314528950ea18f21e33c2780ca193320560ab9552a8538a594a198328648c815c2b4560ab1522a0538a60f81ec3c0680ce1982c0570800fc1f03d0780d41a0330640c41802f05c0881082003e0780e81b03404c09010),(recBits% 11 0xf82f03e0295d2aa50a614ba9652aa3946a8c516a254428750ca14f21e23c2780ca191320560ab14e296528660cb1902b4560ab1542a4538a614a1f03d8780ce1942c8580ac1542003e06c0d41a0320620c01782d0440841001f03a0700d0130240440800f)]
theorem table4 : correct roots z4.1 d4 k4 = true := by decide +kernel
theorem single4 : fast roots z4.1 z4.2 d4 k4 1 = true := by decide +kernel
def q4 := quick z4.1 z4.2 d4 k4 2
theorem step4_0 : (pairRows.take 40).all q4 = true := by decide +kernel
theorem step4_1 : ((pairRows.drop 40).take 40).all q4 = true := by decide +kernel
theorem step4_2 : ((pairRows.drop 40).drop 40).all q4 = true := by decide +kernel
theorem double4 : fast roots z4.1 z4.2 d4 k4 2 = true := by
  change pairRows.all q4 = true
  apply joinRows 40 step4_0
  apply joinRows 40 step4_1
  exact step4_2

theorem tray4 : OddFour.Cells.check roots z4.1 z4.2 d4 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table4 single4 double4
theorem pass4 : certifyFull roots z4.1 z4.2 d4 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray4,by decide +kernel⟩
theorem ready4 : readyFull (base roots) (OddTwo.Small.colour z4.1) z4.2 := wordFull lab tri pass4
def z5 : ℕ × Shade := ((recBits% 11 0x701601c01416824938951219132058084508206304604c01112162884508910a184290510a0118228320620a41402604a0900d00c), 0)
def d5 : Data := ⟨![[(1, 2), (4, 8), (5, 3), (7, 6), (8, 1)], [(2, 1), (3, 8), (5, 5), (7, 2), (8, 4)], [(0, 8), (2, 5), (3, 1), (4, 3), (8, 6)], [(0, 5), (4, 4), (6, 1), (7, 8), (8, 2)]], ![[[34]], [[40], [40, 68], [40, 132]], [[12], [17]], [[129], [68, 129]]]⟩
def k5 : Cache := ![(recBits% 11 0x3e0bc0f80a574aa94d28530a554a28e518a2d44a8750ca14f21e33c2780ca193324640ac1572ac554a714d298330658c91902b8558a91502983e07b0f41a0338660c81642b8550800f81e83c06c0d4198310600bc1702d0440841001f03a0700d81a03204808810),(recBits% 11 0x3e0bc0f80a574aa9429852ca554728c516a2943a8650a790f19e13c0650c9992322640ac1562aa538a694c29432c640ae15a2ac550a914c2943e07a0f01a0338660ca1642c0570ac1542003f07c0d81a8340640c41802f05a0841001f03a0700d81a02604808810),(recBits% 11 0x7c1f82f03e0295d29a50a614b29451ca354628b514a254428750c790f19e23c2780ca192322640ac1572ac550a714d29852c660cb192320568ac1562a8548a814e2983e0790f01a0330640ae1581f83c06c0cc190310600b8110210400780e81c03604c09010),(recBits% 11 0xf82f03e0295d2aa534a14c29652aa514728c516a2944a873c878cf09e032864cc81572aa550a714b294330658ca1902b8568ac1562a8540a714c1ec3d0780d019c330640b21602b84007e0f81e83c06c0d41a0330640c41802f05c0881082003c0740e01b03404c09010)]
theorem table5 : correct roots z5.1 d5 k5 = true := by decide +kernel
theorem single5 : fast roots z5.1 z5.2 d5 k5 1 = true := by decide +kernel
def q5 := quick z5.1 z5.2 d5 k5 2
theorem step5_0 : (pairRows.take 40).all q5 = true := by decide +kernel
theorem step5_1 : ((pairRows.drop 40).take 40).all q5 = true := by decide +kernel
theorem step5_2 : ((pairRows.drop 40).drop 40).all q5 = true := by decide +kernel
theorem double5 : fast roots z5.1 z5.2 d5 k5 2 = true := by
  change pairRows.all q5 = true
  apply joinRows 40 step5_0
  apply joinRows 40 step5_1
  exact step5_2

theorem tray5 : OddFour.Cells.check roots z5.1 z5.2 d5 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table5 single5 double5
theorem pass5 : certifyFull roots z5.1 z5.2 d5 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray5,by decide +kernel⟩
theorem ready5 : readyFull (base roots) (OddTwo.Small.colour z5.1) z5.2 := wordFull lab tri pass5
def z6 : ℕ × Shade := ((recBits% 11 0x380a83c92923126244228430816021242082904a0840c814c1141220428840a3112214420620c214c230450880c41802804c0900a80e), 8)
def d6 : Data := ⟨![[(3, 4), (5, 0), (6, 6), (7, 2), (8, 5)], [(0, 1), (1, 6), (4, 5), (6, 3), (8, 0)], [(0, 0), (2, 7), (4, 4), (5, 5), (8, 1)], [(2, 4), (3, 2), (4, 0), (5, 7), (7, 3)]], ![[[96], [384], [96, 132]], [[66]], [[17]], [[12], [12, 17]]]⟩
def k6 : Cache := ![(recBits% 11 0xf82f034ae9552952ca554a28e518a2d4528950ca14f21e3328644c81582ae554aa14d296528660cb1942b8560aa1522a0538a50f81ec3c8680ce198328640b21602b8560aa1001f83e07a0d81a8340660c01782e0440841001e03a06c0d01902604808810),(recBits% 11 0xf83f05e07c052ba554a69429852ea554a28e51aa3145289510a1cf21e23c2780ca191320560ab15529c528660cb194324640ae15a2b0550a914e2983e07b0f01a0338650c81642c0560800f81e83c06c0d41a0310600b81082003c0740e01b03404c09011),(recBits% 11 0x3e0fc0f80a574aa9429852ca514728d518a2944a8850ea18f21e13c0650c999132055cab15429c530a594a198328648c815c2b0558aa15229c5307c0f61e43c0680ce1902c8580800fc1f03c06a0d0198320620bc170220420800e81c03604c09010),(recBits% 11 0xf83f05e069652aa50a5d4b295518a2d4528850ea19429e43c4784ca193320560ab9562aa538a694c296528660ca1902b8560aa14e2985287c0f61e0340670ca1642b05507e0f81b0350680c81883005e0b41102103e0740e01b02604808810)]
theorem table6 : correct roots z6.1 d6 k6 = true := by decide +kernel
theorem single6 : fast roots z6.1 z6.2 d6 k6 1 = true := by decide +kernel
def q6 := quick z6.1 z6.2 d6 k6 2
theorem step6_0 : (pairRows.take 40).all q6 = true := by decide +kernel
theorem step6_1 : ((pairRows.drop 40).take 40).all q6 = true := by decide +kernel
theorem step6_2 : ((pairRows.drop 40).drop 40).all q6 = true := by decide +kernel
theorem double6 : fast roots z6.1 z6.2 d6 k6 2 = true := by
  change pairRows.all q6 = true
  apply joinRows 40 step6_0
  apply joinRows 40 step6_1
  exact step6_2

theorem tray6 : OddFour.Cells.check roots z6.1 z6.2 d6 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table6 single6 double6
theorem pass6 : certifyFull roots z6.1 z6.2 d6 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray6,by decide +kernel⟩
theorem ready6 : readyFull (base roots) (OddTwo.Small.colour z6.1) z6.2 := wordFull lab tri pass6
def z7 : ℕ × Shade := ((recBits% 11 0x1c0580683505a092464844b642b0908206408508a0113214288508a0112218428600a4144280320600a4140270340640a80c), 1)
def d7 : Data := ⟨![[(0, 4), (3, 6), (5, 5), (6, 3), (8, 2)], [(1, 5), (3, 4), (4, 6), (5, 8), (7, 3)], [(1, 7), (2, 4), (4, 3), (7, 8), (8, 5)], [(0, 3), (2, 0), (6, 6), (7, 7), (8, 4)]], ![[[33]], [[10], [10, 33]], [[20], [20, 129], [20, 384]], [[384], [5, 384], [17, 384]]]⟩
def k7 : Cache := ![(recBits% 11 0xf83f05e0295d2aa50a614ba9652aa514728d518a2d45289510a18f21e13c0650c89902b0558aa95429c530a58cc196320568ab1542a45407c0f61e83c0680ce198328640b21602b8560800fc1e0360680c81883005e0881082003c0700d81a02604808810),(recBits% 11 0x3e0fc0f80a594ae9552852ea594aa9451aa3145a8850ea18f21e23c2780ca193322560ab1552a8538a694c198328640ae1582ac548a614a1f03d8780d019c328640b21602b0550800fc1f0350680c41782d0440840f81d03806c0d01902604808810),(recBits% 11 0x7c1781f014ae95529a50a614b29451ca3145a8750ca14f21e33c4784f0193322640ac1562a8538a694c19832c650c915c2b4560ab1522a0538a614a1f03d8790f01a0338590b01582a83f07c0f01b0350660c41782e05a0881082003a0700d81902604808810),(recBits% 11 0x1f03e0295d2aa50a614b29451ca314528950ea18f21e33c0650c9991320560ab95429a52ca50cc194324640ae15a2b0558aa1522a05307c0f61e83c8780d0198320590b015c2003f07c0f01b0350680cc1883005e0b81102103c0740e01b02604808810)]
theorem table7 : correct roots z7.1 d7 k7 = true := by decide +kernel
theorem single7 : fast roots z7.1 z7.2 d7 k7 1 = true := by decide +kernel
def q7 := quick z7.1 z7.2 d7 k7 2
theorem step7_0 : (pairRows.take 40).all q7 = true := by decide +kernel
theorem step7_1 : ((pairRows.drop 40).take 40).all q7 = true := by decide +kernel
theorem step7_2 : ((pairRows.drop 40).drop 40).all q7 = true := by decide +kernel
theorem double7 : fast roots z7.1 z7.2 d7 k7 2 = true := by
  change pairRows.all q7 = true
  apply joinRows 40 step7_0
  apply joinRows 40 step7_1
  exact step7_2

theorem tray7 : OddFour.Cells.check roots z7.1 z7.2 d7 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table7 single7 double7
theorem pass7 : certifyFull roots z7.1 z7.2 d7 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray7,by decide +kernel⟩
theorem ready7 : readyFull (base roots) (OddTwo.Small.colour z7.1) z7.2 := wordFull lab tri pass7
def batch : Palette := [z4, z5, z6, z7]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready4
  · exact ready5
  · exact ready6
  · exact ready7
end EFL13M33Three.QuadNine.OddFive.Cells.Y16.B4


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y16.B8
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 274, 292, 321]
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

def z8 : ℕ × Shade := ((recBits% 11 0x1c0380282c9292324225c22840c890820940c814c19422825008911121028445089108188308520a0114220310600981282403405c0700c), 1)
def d8 : Data := ⟨![[(2, 2), (4, 4), (5, 3), (6, 5), (8, 0)], [(0, 4), (1, 3), (6, 0), (7, 7), (8, 6)], [(0, 0), (1, 7), (5, 4), (6, 3), (7, 5)], [(2, 0), (4, 2), (5, 5), (7, 8), (8, 4)]], ![[[20], [20, 384]], [[129], [384], [10, 129]], [[3], [3, 96]], [[20], [20, 384]]]⟩
def k8 : Cache := ![(recBits% 11 0x3e0fc0f80a554a69429852ea594aa8e51aa3145a89510a1d432853c8784f0194324640ac1562aa538a614b294330658c915c2b4558aa1522a0530a50f81ec3d0780d01982c8580aa1001f83d06a0d0198320620c01782e05a0881082003a0700d81a0260440800f),(recBits% 11 0x1f05e0295d2aa534a14c29652aa514728c514a1d431e43c6784f0194322640ab9552a8538a694a19832c650c91902b4560aa1522a0538a60f61e83c8780d019c330650c81642c0570800fc1f03c06c0d41903105e0b8110210400740e01b03404c09011),(recBits% 11 0x3e0bc0f80a574aa94d2852ea594aa9451aa314528850ea18f21e13c0650c91902b0558aa95429c530a50cc196324640ae15a2a8548a814c1f03d87a0f21e0338660ca1902c8570ac1001f03d0780d81a8340620c0178220420780e81c03606809011),(recBits% 11 0x1f05e07c052ba534a14c29652aa394628a512a1d432853c8784f0194326648c81582ae558aa94e29a530a594a19832c640ae15a2ac550a91502985287c0f61e83c0680ce1642c0570aa1001f83e07a0d81a8340660c41802f05c0b41082003e0740d81a0260480800f)]
theorem table8 : correct roots z8.1 d8 k8 = true := by decide +kernel
theorem single8 : fast roots z8.1 z8.2 d8 k8 1 = true := by decide +kernel
def q8 := quick z8.1 z8.2 d8 k8 2
theorem step8_0 : (pairRows.take 40).all q8 = true := by decide +kernel
theorem step8_1 : ((pairRows.drop 40).take 40).all q8 = true := by decide +kernel
theorem step8_2 : ((pairRows.drop 40).drop 40).all q8 = true := by decide +kernel
theorem double8 : fast roots z8.1 z8.2 d8 k8 2 = true := by
  change pairRows.all q8 = true
  apply joinRows 40 step8_0
  apply joinRows 40 step8_1
  exact step8_2

theorem tray8 : OddFour.Cells.check roots z8.1 z8.2 d8 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table8 single8 double8
theorem pass8 : certifyFull roots z8.1 z8.2 d8 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray8,by decide +kernel⟩
theorem ready8 : readyFull (base roots) (OddTwo.Small.colour z8.1) z8.2 := wordFull lab tri pass8
def z9 : ℕ × Shade := ((recBits% 11 0x700e00a0d41624423640b0960ac0426829049832824448810a2102885088a10c210310600a4144230320520941201a0320600a80f), 6)
def d9 : Data := ⟨![[(1, 3), (3, 7), (5, 2), (6, 0), (8, 5)], [(3, 0), (5, 3), (6, 7), (7, 2), (8, 4)], [(0, 7), (1, 0), (5, 1), (7, 4), (8, 2)], [(2, 1), (4, 8), (6, 4), (7, 5), (8, 7)]], ![[[10], [66]], [[384]], [[34], [129], [5, 34]], [[132]]]⟩
def k9 : Cache := ![(recBits% 11 0x1f07e0bc0d2ba554a14c29752ca554a28e51aa3145a8950ea19429e43c2780ca191320560ab15529852c660cb1902b8568ab1502985287b0f41e0340670cc194320590b015c2b0550800fc1f03c06c0d41883005e0881082003a0700d01902604808810),(recBits% 11 0x7c1780a574aa94a9852ca554a28e518a2d4528950ea18f21e33c0650c89902b055caa14e29a52ca50cc196328568ac1542a4540a714a1f03d87a0f21a0338660ca1902c0570ac1541f83e07a0d81a0330620c01782204207c0f01d0360680c8130240440800f),(recBits% 11 0x3e0bc0f80a574aa94d28530a594aa9451ca314528950e790f19e13c064cc9191320560ab9562aa550a714d298528660cb192320570aa1522a05307c0f61e83c8780d019c330650c81642b8560800f81e83c06a0d0190310600bc170220420800e01b03404c09011),(recBits% 11 0x7c1781f014ae95528530a594728c516a2944a8750ca14f21e33c0650c99902b055caa94e296528660cb194324640ae15a2ac550a914e2985287c0f41e0340670cc1642c0550800fc1e83606a0d0198320620c01782e05a0841001f03a0700d81a0260480880f)]
theorem table9 : correct roots z9.1 d9 k9 = true := by decide +kernel
theorem single9 : fast roots z9.1 z9.2 d9 k9 1 = true := by decide +kernel
def q9 := quick z9.1 z9.2 d9 k9 2
theorem step9_0 : (pairRows.take 40).all q9 = true := by decide +kernel
theorem step9_1 : ((pairRows.drop 40).take 40).all q9 = true := by decide +kernel
theorem step9_2 : ((pairRows.drop 40).drop 40).all q9 = true := by decide +kernel
theorem double9 : fast roots z9.1 z9.2 d9 k9 2 = true := by
  change pairRows.all q9 = true
  apply joinRows 40 step9_0
  apply joinRows 40 step9_1
  exact step9_2

theorem tray9 : OddFour.Cells.check roots z9.1 z9.2 d9 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table9 single9 double9
theorem pass9 : certifyFull roots z9.1 z9.2 d9 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray9,by decide +kernel⟩
theorem ready9 : readyFull (base roots) (OddTwo.Small.colour z9.1) z9.2 := wordFull lab tri pass9
def z10 : ℕ × Shade := ((recBits% 11 0xe01a0d2464844b840c8990ac041482504206408608c0112222440840a3112218428840c2180290450640c01501a03205c0680c), 4)
def d10 : Data := ⟨![[(0, 1), (2, 2), (5, 6), (6, 8), (8, 7)], [(0, 6), (2, 1), (5, 0), (6, 2), (7, 3)], [(1, 5), (3, 2), (4, 7), (6, 3), (8, 6)], [(1, 0), (3, 7), (4, 6), (7, 8), (8, 5)]], ![[[5], [33], [68]], [[132], [17, 132]], [[24], [6, 24]], [[130]]]⟩
def k10 : Cache := ![(recBits% 11 0x1f07e0bc052ba554a54c29752ca5146a8c516a2944a8850ea18f21e13c0650c9191320558aa14e29852c660c91902b8568aa1502983e07b0f41e43c0680ce198320590b015c2003f07c0f01b0350680cc190310600bc170220420780e81b02604808810),(recBits% 11 0x7c1781f014b295d2aa50a5d4a28d518a2d4528850ea18f21e13c0650c89902b0558aa14e298528660cb192320570ab1542a4540a60f61e83c8780d019c330640b215c2b04007e0f81e03606a0d0198320620c0170220420800e81c03604808810),(recBits% 11 0x3e0fc1780a574aa9429852ea594aa9451ca3545a89510a1d431e43c4784ca191320560aa95429c530a58cc196328640ae15a2b0548a814c2943e0780d019c328640b21602a84007e0f81b0350680c41802f05a0841001f03a0700d81a03204c08810),(recBits% 11 0x3e0bc0f80a574aa9429852ca554728c50ea19429e33c4784f0194326644ac1572ac550a714d29852c660ca1902b8568ac1562a4540a714a1f03d8780d019c328640b21602b05507e0f81e03606a0d01883005e0881081f03a06c0d01902604808810)]
theorem table10 : correct roots z10.1 d10 k10 = true := by decide +kernel
theorem single10 : fast roots z10.1 z10.2 d10 k10 1 = true := by decide +kernel
def q10 := quick z10.1 z10.2 d10 k10 2
theorem step10_0 : (pairRows.take 40).all q10 = true := by decide +kernel
theorem step10_1 : ((pairRows.drop 40).take 40).all q10 = true := by decide +kernel
theorem step10_2 : ((pairRows.drop 40).drop 40).all q10 = true := by decide +kernel
theorem double10 : fast roots z10.1 z10.2 d10 k10 2 = true := by
  change pairRows.all q10 = true
  apply joinRows 40 step10_0
  apply joinRows 40 step10_1
  exact step10_2

theorem tray10 : OddFour.Cells.check roots z10.1 z10.2 d10 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table10 single10 double10
theorem pass10 : certifyFull roots z10.1 z10.2 d10 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray10,by decide +kernel⟩
theorem ready10 : readyFull (base roots) (OddTwo.Small.colour z10.1) z10.2 := wordFull lab tri pass10
def z11 : ℕ × Shade := ((recBits% 11 0xe01a0d24e2544989108191321582b01092104106048911122042c450861081883005208a0c41482804e0500700d), 0)
def d11 : Data := ⟨![[(0, 3), (4, 8), (5, 1), (6, 5), (7, 4)], [(2, 6), (3, 4), (6, 3), (7, 8), (8, 5)], [(1, 5), (5, 6), (6, 1), (7, 7), (8, 3)], [(1, 2), (2, 3), (4, 1), (5, 7), (8, 6)]], ![[[33], [20, 33]], [[132], [10, 132]], [[130]], []]⟩
def k11 : Cache := ![(recBits% 11 0x1f07e0bc0f80a594ae94d2852ca554a28d516a294428750c790f09e0328648c81582ac554aa14e298528660cb192320568ab1542a45307c0f41e0338660c81642c0570800fc1f03d0780d81a8340660c41802f0440841001f03c0740e01a02604808810),(recBits% 11 0x7c1781f014ae9552852ca554728c516a2944a8750ca14f21e33c2780ca193322640ac1572aa538a594a19832c650c815c2b4560aa15029c530a50f61e83c0680ce1982c8580ae1582a84007e0f81b0350640c41782d0440841001f03a0700d81a02604808810),(recBits% 11 0x1f05e07c052ba534a14c29652aa3945a8950ea19429e43c6780ca193322640ac1552a8538a694b19832c650c815c2b4560a915029c3e07b0f41e4340670cc194320590b015c2b0550800fc1f03d0780d41a0330620c01782e05a0881082003e0740e01a03204c09011),(recBits% 11 0xf83f05e0695d29a50a614ba96528a3946a8b512a2143a8650a790f11e132864cc89902b0558aa14e29a530a58cc194324640ae1582ac548a714c2943e07b0f21e0340670c81642c0560800fc1f03606a0d01883005e0b8168220420800e81c03204808810)]
theorem table11 : correct roots z11.1 d11 k11 = true := by decide +kernel
theorem single11 : fast roots z11.1 z11.2 d11 k11 1 = true := by decide +kernel
def q11 := quick z11.1 z11.2 d11 k11 2
theorem step11_0 : (pairRows.take 40).all q11 = true := by decide +kernel
theorem step11_1 : ((pairRows.drop 40).take 40).all q11 = true := by decide +kernel
theorem step11_2 : ((pairRows.drop 40).drop 40).all q11 = true := by decide +kernel
theorem double11 : fast roots z11.1 z11.2 d11 k11 2 = true := by
  change pairRows.all q11 = true
  apply joinRows 40 step11_0
  apply joinRows 40 step11_1
  exact step11_2

theorem tray11 : OddFour.Cells.check roots z11.1 z11.2 d11 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table11 single11 double11
theorem pass11 : certifyFull roots z11.1 z11.2 d11 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray11,by decide +kernel⟩
theorem ready11 : readyFull (base roots) (OddTwo.Small.colour z11.1) z11.2 := wordFull lab tri pass11
def batch : Palette := [z8, z9, z10, z11]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready8
  · exact ready9
  · exact ready10
  · exact ready11
end EFL13M33Three.QuadNine.OddFive.Cells.Y16.B8


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y16.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 274, 292, 321]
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

def z12 : ℕ × Shade := ((recBits% 11 0xe02c038028244989108591ac25808450520640a604c014222444485109210288440870a4144280450620c01502904c0900d816), 6)
def d12 : Data := ⟨![[(3, 1), (5, 7), (6, 2), (7, 0), (8, 5)], [(0, 7), (4, 8), (5, 2), (6, 5), (7, 1)], [(1, 5), (3, 7), (4, 1), (7, 3), (8, 8)], [(0, 3), (1, 2), (2, 5), (6, 0), (8, 4)]], ![[[264], [384]], [[17], [33]], [[384], [34, 384]], [[3], [5], [5, 66]]]⟩
def k12 : Cache := ![(recBits% 11 0x3e0bc052ba52a614aa9451ca3145a8a512a1d432853c878cf0194326644c81582ae554aa14e29a528660cb1942b8568ac1522a0538a50f81e83c8680ce198320590b01582a84007e0f81e83606a0d01983005e0b81102104007c0f01d03806c0d0190260440800f),(recBits% 11 0xf83f05e069652ba534a14ba95528a354628b514a2143a863c8784f0194324640ac1562aa550a714c296330658c91902b4558aa1522a03e07b0f41e0340670cc1642c04007e0f81e83c06c0d41a0330640c41782e0440841001e03a0700d81a02604808810),(recBits% 11 0x7c1780a574aa9429852ca554a28e518a2d44a8750ca14f21e23c2780ca193322640ac1572ac554aa14e29a530660cb194320570ad1562a0538a614a1f03d8780d019c320590b01582a84007c0f01b0350680c41802f0420800f81d03806c0d01902604808810),(recBits% 11 0xf83f05e07c052ba554a14c297528a354628a512a2143a863c8788f0992322640ac1552a8538a614a196328648c815c2b4560aa1522a0538a60f81e83c8780d019c328640b21602b84007e0f41b0350680c81883005c0881081e03806809811)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x1c058068349292324224c235868450820a41282102981300508a011321028445089108180228440640c01482804c0941201a02c0540700c), 2)
def d13 : Data := ⟨![[(0, 0), (1, 8), (2, 1), (7, 4), (8, 5)], [(4, 7), (5, 4), (6, 6), (7, 5), (8, 0)], [(1, 0), (3, 4), (4, 6), (6, 7), (8, 3)], [(0, 8), (3, 6), (4, 4), (5, 0), (7, 1)]], ![[[3], [6], [3, 132]], [[80], [384]], [[10], [10, 80]], [[24], [33]]]⟩
def k13 : Cache := ![(recBits% 11 0x3e0bc0f80a574aa9429852aa514728c514a2543a863c878cf11e13c064cc9191320560ab95429c534a50cc196328648c815c2b4560aa1522a05307c0f61e43c0680ce1942c8580ae1581f83d0780d81a8340640c41802f05c0880f01d03806809011),(recBits% 11 0xf81f014ae95529a50a614b295528a394628b512a1d432853c878cf0194322560ab9552a8538a694b294330658ca1902b8568aa1522a0538a50f81ec3d0790ce198328590b015c2b04007c0f41e03606a0d0198320620c01782e0440841001e03a0700d0190260440800f),(recBits% 11 0x1f07e07c052ba554a14ba9652aa514728c516a254428750ca14f11e13c0650c89902b0558aa95429c530a58cc196328640ae15a2ac548a814e2985287c0f61e0340670ca1602b0550800fc1f03c06a0d01882f05a0881082003a0700d01902604808810),(recBits% 11 0x3e0fc1780a594ae9529752ca554a28d518a2d4528850ea18f21e23c2780ca193322640ac1572ac554a694c296528660ca1902b8560aa14e2983d8780d0194320590b01582003f07c0f01b0350680c81883005e0881081f03c0740e01b02604808810)]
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
def z14 : ℕ × Shade := ((recBits% 11 0x38028350492708a10c20642c81612c158084904982280428848a21402244408610a1842905008c0c81882a0480600a80f), 1)
def d14 : Data := ⟨![[(1, 5), (2, 7), (4, 8), (5, 0), (8, 6)], [(3, 0), (4, 6), (6, 7), (7, 8), (8, 2)], [(0, 7), (2, 3), (3, 8), (5, 2), (7, 6)], [(1, 7), (4, 3), (6, 8), (7, 5), (8, 4)]], ![[[20], [20, 33]], [[24], [264]], [[5], [12], [33]], []]⟩
def k14 : Cache := ![(recBits% 11 0x7c1f82f03e0295d2aa50a614ba96528a3946a8c516a2543a8650a790f11e13c0650c9991320560ab15429a530a58cc194324570ac15629c530a50f81ec3c8780d019c2c8580ac1541f83e0780d81a8340660c41802f05c0b4110210400740e01b03204c09010),(recBits% 11 0x3e0bc0f80a574a54c29652aa514628b514a2543a863c878cf09e032864cc81582ae554a714d294330658ca1922b8568ac1562a8548a814e2943d87a0d019c330640b21602b8550800fc1f03606a0d0198310600bc170220420800f81e03806c0d0190260440800f),(recBits% 11 0x7c1f82f03e029652ba52a5d4b294518a2d4528850ea18f21e23c2780ca193324644c81582ae558aa14d29852ca50cc192320570ac15429c5307c0f21e0340670cc1902c8580ae1581f83c06c0d4198320620c0170220420800f01d03604c09010),(recBits% 11 0x1f05e07c052ba554a54b295528a394628b512a1d432853c6784f0194326640ac1572aa550a714d296330650c91902b8568ac1522a0538a614a1f03d87a0f01a0330640b015c2a84007e0f81e83c06a0d0198310600bc1702d0440841001f03a0700d81a03204c09010)]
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
def z15 : ℕ × Shade := ((recBits% 11 0x1c05802835059231219132164084908a0b40a810c014228044c51889110218308600a411c190300540940d0190300500700c), 5)
def d15 : Data := ⟨![[(0, 7), (4, 2), (5, 6), (7, 1), (8, 4)], [(0, 0), (1, 2), (4, 6), (5, 7), (6, 3)], [(1, 6), (2, 0), (6, 2), (7, 4), (8, 7)], [(3, 6), (4, 7), (6, 4), (7, 2), (8, 3)]], ![[[33]], [[34], [66], [17, 34]], [[6], [66], [132]], [[24]]]⟩
def k15 : Cache := ![(recBits% 11 0xf82f03e0295d2aa534a14c295528a394628b514a2543a863c8784f0194326648c81582ae558aa95429c534a614b294330658c91902b8568ab1542a05307c0f61e83c0670cc1902c8580ae1001f83e07a0f01a8340660c81883005e0881082003e0740d81a02604808810),(recBits% 11 0xf84f07e0bc0f80a594ae95529530a5d4aa9451ca354628a510a1d431e23c2780c999132055cab1552a8534a60cc194324640ac1542a4538a60f61e43c0680ce194320590b01582003f07c0f41e03606a0d0190310600bc1102003c0740e01b03404c09011),(recBits% 11 0x3e0bc0f80a574aa9429852ca394628b512a1d432853c878cf09e032864cc89902b055caa14e29a330658ca192320570ad1582ac548a714c2943e07b0f41e43c0680cc1902c8580ae1582a84007e0f81e0360680cc1883005c0b41082003a0700d81902604808810),(recBits% 11 0x1f05e07c052ba554a54c29652aa394628b514a1d432853c878cf09e032864cc81582ae554aa14e29a52ca50cc196328648ad1582ac550a91502985287b0f41a0338640b21602b8550800fc1f03d06c0d41983105e0b8110210400780e81c0360680c8130240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y16.B12
