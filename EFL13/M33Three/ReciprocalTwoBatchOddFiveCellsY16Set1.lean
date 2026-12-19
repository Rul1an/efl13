module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y16.B16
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

def z16 : ℕ × Shade := ((recBits% 11 0x1c058070049189108d90b20584b0509a0a40a608c01412204288490814422c43085108144280470640c0150290480580700c), 8)
def d16 : Data := ⟨![[(1, 3), (4, 4), (5, 0), (6, 6), (8, 5)], [(0, 6), (4, 7), (5, 3), (7, 1), (8, 4)], [(2, 6), (3, 2), (6, 4), (7, 5), (8, 3)], [(0, 3), (3, 7), (4, 5), (5, 1), (8, 6)]], ![[[96], [20, 96], [96, 130]], [[33], [384], [33, 130]], [[12]], [[9], [33]]]⟩
def k16 : Cache := ![(recBits% 11 0x3e0fc1781f014ae95529a50a614ba9652aa514728d518a254428750ca14f09e0328648c81582ac554aa14e29852c660cb1902b8568ab1522a0530a50f81ec3c0680ce1982c8580ae1541f83e07a0f01b0340660c41802f05c0b41102103e0740e01b03204808810),(recBits% 11 0x3e0bc052ba554a69429852ca554a28c516a2944a8750c790f19e13c0650c9992320560ab1552a8538a694c29432c648c815c2b4558aa1522a03e07b0f41e0340670c81642c0570800fc1f03d0780d81a8340660c41782e0440841001f03c0700d81a02604808810),(recBits% 11 0xf82f03e0295d2aa50a614b29551ca2d4528950ea14f21e13c0650c99902b055caa94e29a52ca50cc196320570ad1582ac550a915029c530a50f81ec3d0780ce198328590b015c2b0550800f81b0350680c41802f05a0881082003e0740e01a0260440800f),(recBits% 11 0xf83f05e0295d2aa50a614ba9652aa514728d518a2d45289510a1d431e43c2780ca193322640ac1562aa550a714d298528660ca1902b8560ab1542a45387c0f61e0340670ca1642c0560800fc1e0350680c81882f0440841001f03c0740e01b03404c09010)]
theorem table16 : correct roots z16.1 d16 k16 = true := by decide +kernel
theorem single16 : fast roots z16.1 z16.2 d16 k16 1 = true := by decide +kernel
def q16 := quick z16.1 z16.2 d16 k16 2
theorem step16_0 : (pairRows.take 40).all q16 = true := by decide +kernel
theorem step16_1 : ((pairRows.drop 40).take 40).all q16 = true := by decide +kernel
theorem step16_2 : ((pairRows.drop 40).drop 40).all q16 = true := by decide +kernel
theorem double16 : fast roots z16.1 z16.2 d16 k16 2 = true := by
  change pairRows.all q16 = true
  apply joinRows 40 step16_0
  apply joinRows 40 step16_1
  exact step16_2

theorem tray16 : OddFour.Cells.check roots z16.1 z16.2 d16 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table16 single16 double16
theorem pass16 : certifyFull roots z16.1 z16.2 d16 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray16,by decide +kernel⟩
theorem ready16 : readyFull (base roots) (OddTwo.Small.colour z16.1) z16.2 := wordFull lab tri pass16
def z17 : ℕ × Shade := ((recBits% 11 0x700d06a0b24e24422840c859021242082903205408604a1141280440858a0112220430840c4144280450640c4148270340640c016), 8)
def d17 : Data := ⟨![[(1, 6), (3, 0), (5, 7), (7, 1), (8, 4)], [(2, 0), (5, 4), (6, 5), (7, 6), (8, 3)], [(0, 1), (1, 5), (4, 6), (6, 4), (8, 7)], [(0, 3), (3, 7), (4, 5), (5, 6), (8, 0)]], ![[[40], [130], [40, 130]], [[132], [34, 132]], [[80], [3, 80], [33, 80]], [[33], [264], [34, 264]]]⟩
def k17 : Cache := ![(recBits% 11 0xf82f03e0295d2aa50a614b295528a3145a8950ca14f21e33c2780ca193322640ac1562aa550a714d29852c660c815c2b4558a91502985287b0f41e0340670cc194320590b015c2b0550800fc1f03606a0d01883005e0b41102103e0700d81a03204c09011),(recBits% 11 0x3e0bc0f80a574a69429852aa394628a512a1d432853c878cf0194326644c81582ae554a714d296528660cb194320568ac1542a4540a50f81ec3d0780ce198328590b015c2b0550800f81e83606a0d0198320620c01782e05a0881082003e0740e01b02604808810),(recBits% 11 0x3e0fc1781f014ae95528530a5d4b29451ca314528850ea18f21e23c2780c89902b0558aa94e298528660cb194324570ad1582a8548a814e1f03c8780d019c328640b21602b04007e0f41e03606a0d0190310600bc170210400780e81b03404c09011),(recBits% 11 0xf83f05e07c052ba50a614ba95528a3946a8c516a2944a8850e790f11e13c0650c99902b055cab1552a8538a694c296528660ca1902b8560ab1522983e07b0f01a0338650b21602b04007c0f01b0350680c81883005e0881082003c0740e01b03404808810)]
theorem table17 : correct roots z17.1 d17 k17 = true := by decide +kernel
theorem single17 : fast roots z17.1 z17.2 d17 k17 1 = true := by decide +kernel
def q17 := quick z17.1 z17.2 d17 k17 2
theorem step17_0 : (pairRows.take 40).all q17 = true := by decide +kernel
theorem step17_1 : ((pairRows.drop 40).take 40).all q17 = true := by decide +kernel
theorem step17_2 : ((pairRows.drop 40).drop 40).all q17 = true := by decide +kernel
theorem double17 : fast roots z17.1 z17.2 d17 k17 2 = true := by
  change pairRows.all q17 = true
  apply joinRows 40 step17_0
  apply joinRows 40 step17_1
  exact step17_2

theorem tray17 : OddFour.Cells.check roots z17.1 z17.2 d17 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table17 single17 double17
theorem pass17 : certifyFull roots z17.1 z17.2 d17 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray17,by decide +kernel⟩
theorem ready17 : readyFull (base roots) (OddTwo.Small.colour z17.1) z17.2 := wordFull lab tri pass17
def z18 : ℕ × Shade := ((recBits% 11 0x701601c0141a4949189312211b2058282d03204304604c014322444085109114220428840c41802904608a0c41502604a0900c017), 6)
def d18 : Data := ⟨![[(1, 7), (4, 1), (5, 8), (6, 3), (8, 2)], [(0, 2), (3, 3), (4, 0), (7, 4), (8, 1)], [(0, 1), (2, 7), (5, 4), (6, 2), (8, 0)], [(1, 2), (4, 7), (5, 1), (6, 0), (7, 3)]], ![[[80], [96], [80, 384]], [], [[96], [3, 96]], [[96], [96, 130]]]⟩
def k18 : Cache := ![(recBits% 11 0x3e0fc1781a574a69429852ea594aa9451ca3545a89510a1d432853c8784ca1902b0558aa95429c530a58cc196324640ae15a2ac548a614a1f03d87a0f01a0338660c81642c0570aa0fc1f03d0780d81a8340660c41802f05c0881082003a0700d01902604808810),(recBits% 11 0x3e0bc0f80a574aa9429852aa514728c516a2944a8750c790f19e23c2780ca193322640ac1572ac554aa14e29a530a594a19832c640ae15a2b0558aa1522a05387c0f61e0340650c81642c0560800fc1f0360680c81883005e0841001f03c0740e01b03404c09010),(recBits% 11 0xf83f05e0295d2aa534a14ba96528a3946a8c516a2944a8850ea18f21e0328648c89902b0558aa14e29852ca50cb192320570ad1562a8548a814c1f03d87a0f21e0340670c81642c0570ac1001f03c06c0d4198320620c0178220420800e81c03604808810),(recBits% 11 0x7c1f82f014b295d2aa534a14b295528a354628b510a1d432853c8780ca192320560ab1552a8538a614b198324640ae15a2ac540a614a1f03d87a0f01a0338660c81642c0570aa1001f83e07a0d81a8340660c41802f05a0881081f03a0700d81a03204c08810)]
theorem table18 : correct roots z18.1 d18 k18 = true := by decide +kernel
theorem single18 : fast roots z18.1 z18.2 d18 k18 1 = true := by decide +kernel
def q18 := quick z18.1 z18.2 d18 k18 2
theorem step18_0 : (pairRows.take 40).all q18 = true := by decide +kernel
theorem step18_1 : ((pairRows.drop 40).take 40).all q18 = true := by decide +kernel
theorem step18_2 : ((pairRows.drop 40).drop 40).all q18 = true := by decide +kernel
theorem double18 : fast roots z18.1 z18.2 d18 k18 2 = true := by
  change pairRows.all q18 = true
  apply joinRows 40 step18_0
  apply joinRows 40 step18_1
  exact step18_2

theorem tray18 : OddFour.Cells.check roots z18.1 z18.2 d18 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table18 single18 double18
theorem pass18 : certifyFull roots z18.1 z18.2 d18 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray18,by decide +kernel⟩
theorem ready18 : readyFull (base roots) (OddTwo.Small.colour z18.1) z18.2 := wordFull lab tri pass18
def z19 : ℕ × Shade := ((recBits% 11 0x701601a0b4124944b84508610322640b0508a104148250420630460489909142280420620a0118228440640c4140270340600700d), 2)
def d19 : Data := ⟨![[(1, 4), (4, 3), (5, 7), (7, 0), (8, 5)], [(0, 5), (1, 3), (2, 7), (6, 4), (8, 1)], [(4, 5), (5, 8), (6, 7), (7, 1), (8, 0)], [(3, 0), (4, 6), (5, 5), (6, 1), (7, 8)]], ![[[34], [130]], [[6]], [[80], [33, 80]], [[80], [96], [9, 96]]]⟩
def k19 : Cache := ![(recBits% 11 0x7c1781f014ae94d28530a594a28e516a2543a863c878cf09e0328648c81582ae558aa95429c534a614b19832c640ae1562a4540a614a1f03d87a0d019c330640b21602a84007e0f81e83c06c0d41a0330620c01782e05a0841001f03a06c0d01902604808810),(recBits% 11 0x7c1f82f03e0295d29a50a614ba9451ca354528950ea18f21e23c2780ca192322640ac1552a8538a614a19832c650c815c2b4560aa15029c5307c0f41e43c0670ca1902c8580ac1001f83d0780d41a0320620c01782e0440840e81c03404c09011),(recBits% 11 0x3e0bc0f80a574a69429852ca554a28e516a2944a8750ca14f21e33c064cc89582ae550a714d296528660cb194320568ac1542a4538a50f81ec3d0790d0198328590b01582003f07c0f41e0360680cc190310600bc168220420800f81c0360680c8130240440800f),(recBits% 11 0x7c1f82f014b295d2aa52a5d4b295528a354628b514a2143a8650a790f0194324558aa95429c530a594a19832c648ae15a2ac548a614a1f03d87a0d0198320590b015c2a84007e0f81b0340660c01782e0440840f81e03a0700d81a0260480880f)]
theorem table19 : correct roots z19.1 d19 k19 = true := by decide +kernel
theorem single19 : fast roots z19.1 z19.2 d19 k19 1 = true := by decide +kernel
def q19 := quick z19.1 z19.2 d19 k19 2
theorem step19_0 : (pairRows.take 40).all q19 = true := by decide +kernel
theorem step19_1 : ((pairRows.drop 40).take 40).all q19 = true := by decide +kernel
theorem step19_2 : ((pairRows.drop 40).drop 40).all q19 = true := by decide +kernel
theorem double19 : fast roots z19.1 z19.2 d19 k19 2 = true := by
  change pairRows.all q19 = true
  apply joinRows 40 step19_0
  apply joinRows 40 step19_1
  exact step19_2

theorem tray19 : OddFour.Cells.check roots z19.1 z19.2 d19 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table19 single19 double19
theorem pass19 : certifyFull roots z19.1 z19.2 d19 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray19,by decide +kernel⟩
theorem ready19 : readyFull (base roots) (OddTwo.Small.colour z19.1) z19.2 := wordFull lab tri pass19
def batch : Palette := [z16, z17, z18, z19]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready16
  · exact ready17
  · exact ready18
  · exact ready19
end EFL13M33Three.QuadNine.OddFive.Cells.Y16.B16


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y16.B20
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

def z20 : ℕ × Shade := ((recBits% 11 0x701600a0f24624421840c890921141281902a04300508a090a212420510a0116214420630a4114190310600a8148190300500700c), 2)
def d20 : Data := ⟨![[(0, 4), (2, 8), (5, 7), (6, 5), (8, 0)], [(0, 6), (2, 5), (5, 4), (6, 3), (8, 7)], [(1, 0), (4, 5), (5, 6), (7, 1), (8, 4)], [(1, 4), (3, 1), (4, 7), (7, 8), (8, 6)]], ![[[68], [33, 68], [68, 129]], [[33], [12, 33], [33, 384]], [[384], [10, 384], [34, 384]], [[10], [24], [10, 129]]]⟩
def k20 : Cache := ![(recBits% 11 0x1f05e07c052ba554a69429852ea594a28e51aa3145a8a512a21431e43c2780ca192322640ab15429c52ca50cc192320570ad1542a4540a60f81ec3d0780d019c330590b015c2b04007e0f01b0350680cc1903005e0b8110210400780e81c03604c08810),(recBits% 11 0x7c1f82f014aa94d28530a5d4b28e51aa3145a8a510a1d431e43c2780ca192322560ab15429852ca50cc196320570ad1562a8548a60f81ec3d0790f01a0338640b21602b85607e0f81e03606a0d0198310600bc170220400780e81c03604c09011),(recBits% 11 0x7c1780a574aa94d28530a554a28e518a2d44a8750ca14f21e13c0650c99902b055cab15529c534a614b19832c640ae15a2ac548a814c2943e07b0f41e0338660c81642c0570aa1001f83e07a0f01b0350660c41802f05c0881082003e0740d81a03204c09011),(recBits% 11 0x1f05e07c052ba554a14b295528a394628b512a19429e43c6788f0193322640ac1572ac554aa14e29a52c660cb194320570ac1562a4540a714c2943e0780d019c328590b01582a84007e0f01a8340620c01782d0440841001f03a0700d81902604808810)]
theorem table20 : correct roots z20.1 d20 k20 = true := by decide +kernel
theorem single20 : fast roots z20.1 z20.2 d20 k20 1 = true := by decide +kernel
def q20 := quick z20.1 z20.2 d20 k20 2
theorem step20_0 : (pairRows.take 40).all q20 = true := by decide +kernel
theorem step20_1 : ((pairRows.drop 40).take 40).all q20 = true := by decide +kernel
theorem step20_2 : ((pairRows.drop 40).drop 40).all q20 = true := by decide +kernel
theorem double20 : fast roots z20.1 z20.2 d20 k20 2 = true := by
  change pairRows.all q20 = true
  apply joinRows 40 step20_0
  apply joinRows 40 step20_1
  exact step20_2

theorem tray20 : OddFour.Cells.check roots z20.1 z20.2 d20 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table20 single20 double20
theorem pass20 : certifyFull roots z20.1 z20.2 d20 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray20,by decide +kernel⟩
theorem ready20 : readyFull (base roots) (OddTwo.Small.colour z20.1) z20.2 := wordFull lab tri pass20
def z21 : ℕ × Shade := ((recBits% 11 0x1c058070050492524224c23642c8161213414824c118130044485108142224440870c41802905108a1101802a0520a01302502c0540a00e), 0)
def d21 : Data := ⟨![[(4, 8), (5, 1), (6, 6), (7, 5), (8, 4)], [(0, 5), (1, 1), (2, 3), (6, 8), (8, 6)], [(0, 2), (1, 8), (3, 4), (4, 7), (7, 1)], [(2, 4), (4, 1), (5, 6), (7, 2), (8, 3)]], ![[], [[66], [20, 66]], [[3], [10], [3, 384]], [[20], [20, 384]]]⟩
def k21 : Cache := ![(recBits% 11 0xf82f03e0295d2aa52a614b29551ca2d4528950ea19429e43c6780ca193322560ab9552a8538a594a19832c650c815c2b4560aa1522a05387c0f41e4340670ca1642c0570ac1001f83e0780d81a8340660c81883005c0b41102104007c0f01d03806c0d0190240440800f),(recBits% 11 0x7c1f82f03e0295529a50a614aa9451aa3145289510a1d431e43c4784f0194324644c81582aa550a714c19832c650c91902b8568aa15229c5307c0f61e83c8670ca1902c8580ac1001f83c06c0d41a0320600bc170220420780e81c03404c09011),(recBits% 11 0x1f05e07c052ca574a14ba96528a354628a510a1d431e43c4784f0194324644c81582ae558aa94e29a530a50cc196324570ad1582a8548a814e1f03c8780d0198328640b215c2b03f07a0f01b0320620c0170220420800f01d03606809812),(recBits% 11 0x1f05e07c052ba554a69429852ca554728b514a2543a8650a790f19e13c0650c9992320560ab15529c534a614b294330648c815a2ac550a91502985287c0f61e83c0680ce1602b8550800fc1f03606a0d0198320620c01702d0440841001f03a0700d81a02604808810)]
theorem table21 : correct roots z21.1 d21 k21 = true := by decide +kernel
theorem single21 : fast roots z21.1 z21.2 d21 k21 1 = true := by decide +kernel
def q21 := quick z21.1 z21.2 d21 k21 2
theorem step21_0 : (pairRows.take 40).all q21 = true := by decide +kernel
theorem step21_1 : ((pairRows.drop 40).take 40).all q21 = true := by decide +kernel
theorem step21_2 : ((pairRows.drop 40).drop 40).all q21 = true := by decide +kernel
theorem double21 : fast roots z21.1 z21.2 d21 k21 2 = true := by
  change pairRows.all q21 = true
  apply joinRows 40 step21_0
  apply joinRows 40 step21_1
  exact step21_2

theorem tray21 : OddFour.Cells.check roots z21.1 z21.2 d21 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table21 single21 double21
theorem pass21 : certifyFull roots z21.1 z21.2 d21 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray21,by decide +kernel⟩
theorem ready21 : readyFull (base roots) (OddTwo.Small.colour z21.1) z21.2 := wordFull lab tri pass21
def z22 : ℕ × Shade := ((recBits% 11 0x700d06a0b4124949089512591ac041481502142280440848a2112220428610a6118188300500981201a0320600b015), 1)
def d22 : Data := ⟨![[(2, 2), (3, 7), (4, 3), (5, 8), (7, 6)], [(1, 8), (4, 7), (6, 6), (7, 5), (8, 4)], [(1, 5), (3, 6), (5, 7), (6, 4), (8, 3)], [(0, 8), (4, 0), (5, 6), (6, 3), (7, 7)]], ![[[12], [20], [24]], [[80], [130], [80, 130]], [[34], [40]], [[96], [129], [96, 129]]]⟩
def k22 : Cache := ![(recBits% 11 0x3e0fc1781a594ae9552852ea594aa8d518a2d4528850ca14f21e23c2780ca193322640ac1572ac554a714d29852c660ca1902b8558aa15229c5307c0f61a0328590b01582a84007e0d81a8340640c41802f05a0881082003806c0d0130240440800f),(recBits% 11 0xf82f03e0295d2aa534a14c29652aa514628b512a1d432853c878cf09e0328640ac1572aa550a714d29632c650c91902b8568ac1562a4540a714c2943e07b0f41e0340670cc1602b8550800fc1f03d0780d81a8340660c41782e05a0881082003a0700d01902604808810),(recBits% 11 0xf83f05e07c052ba554a14c29752ca554a28e518a2d4428750ca14f21e13c0650c91912b0558aa95429c530a58cc1902b4558a91502985287c0f61e83c0680ce198328640b215c2b05507e0f81e03606a0d01883005e0881081f03a0700d81902604808810),(recBits% 11 0xf83f05e07c052ca574aa9429752ca5146a8c516a2943a863c8780ca192320560ab1552a8538a614b294330658c91902b8558aa1522a05307c0f61e83c0680ce1982c8580ae1001f03d0780d81a8340660c81883005e0b81082003e0780e81c03404c09011)]
theorem table22 : correct roots z22.1 d22 k22 = true := by decide +kernel
theorem single22 : fast roots z22.1 z22.2 d22 k22 1 = true := by decide +kernel
def q22 := quick z22.1 z22.2 d22 k22 2
theorem step22_0 : (pairRows.take 40).all q22 = true := by decide +kernel
theorem step22_1 : ((pairRows.drop 40).take 40).all q22 = true := by decide +kernel
theorem step22_2 : ((pairRows.drop 40).drop 40).all q22 = true := by decide +kernel
theorem double22 : fast roots z22.1 z22.2 d22 k22 2 = true := by
  change pairRows.all q22 = true
  apply joinRows 40 step22_0
  apply joinRows 40 step22_1
  exact step22_2

theorem tray22 : OddFour.Cells.check roots z22.1 z22.2 d22 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table22 single22 double22
theorem pass22 : certifyFull roots z22.1 z22.2 d22 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray22,by decide +kernel⟩
theorem ready22 : readyFull (base roots) (OddTwo.Small.colour z22.1) z22.2 := wordFull lab tri pass22
def z23 : ℕ × Shade := ((recBits% 11 0xe01c012462544884508591321640b0d0921141281902182300508a0910212420510840a4114220310600a01281b02c0540a00e), 0)
def d23 : Data := ⟨![[(1, 6), (4, 1), (5, 7), (7, 4), (8, 8)], [(1, 7), (2, 5), (3, 8), (4, 2), (5, 6)], [(0, 6), (3, 5), (4, 7), (6, 8), (8, 4)], [(0, 8), (5, 3), (6, 2), (7, 1), (8, 7)]], ![[], [[6], [6, 80]], [[80], [264], [40, 80]], [[33], [384], [9, 384]]]⟩
def k23 : Cache := ![(recBits% 11 0x7c1781f014ae95529530a594aa8e518a2d44a8750ca14f21e33c2780ca193324560ab9562a8538a694c296330648c815c2b4558a91502943e07b0f41e0340660c81642c0570aa1001f83e07a0f01b0350680c41802f05c0b41082003e0740e01a03204c08810),(recBits% 11 0x7c2783f05e07c052ba534a14ba96528a394628b512a2143a853c6788f0192322640ac1572ac550a714d29852c658c91902b4560ab15029c530a50f81e43c0680cc1902c8570ac1542003f0780d81a8330620b8168220420740e01b02604808810),(recBits% 11 0xf83f05e07c052ba54a614ba9652aa3946a8c516a2944a8850e790f11e0328644ac1562aa550a714c296528658ca1902b8568ac1562a8548a814e2983e07b0f019c328640b21602b04007e0f81e03606a0d0190310600bc1102003e0780e81c03404808810),(recBits% 11 0x7c1780a574aa94d28530a594aa9451ca2d4528950ea18f21e33c0650c9991320560aa95429c534a50cc196328640ae15a2b0550a914e1f03d87a0f21e0340670cc194320590b015c2003f07c0f01b0340660c81883005c0881082003e0700d81a02604808810)]
theorem table23 : correct roots z23.1 d23 k23 = true := by decide +kernel
theorem single23 : fast roots z23.1 z23.2 d23 k23 1 = true := by decide +kernel
def q23 := quick z23.1 z23.2 d23 k23 2
theorem step23_0 : (pairRows.take 40).all q23 = true := by decide +kernel
theorem step23_1 : ((pairRows.drop 40).take 40).all q23 = true := by decide +kernel
theorem step23_2 : ((pairRows.drop 40).drop 40).all q23 = true := by decide +kernel
theorem double23 : fast roots z23.1 z23.2 d23 k23 2 = true := by
  change pairRows.all q23 = true
  apply joinRows 40 step23_0
  apply joinRows 40 step23_1
  exact step23_2

theorem tray23 : OddFour.Cells.check roots z23.1 z23.2 d23 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table23 single23 double23
theorem pass23 : certifyFull roots z23.1 z23.2 d23 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray23,by decide +kernel⟩
theorem ready23 : readyFull (base roots) (OddTwo.Small.colour z23.1) z23.2 := wordFull lab tri pass23
def batch : Palette := [z20, z21, z22, z23]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready20
  · exact ready21
  · exact ready22
  · exact ready23
end EFL13M33Three.QuadNine.OddFive.Cells.Y16.B20


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y16.B24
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

def z24 : ℕ × Shade := ((recBits% 11 0x701601c0141682490845085912c34228410520840c814c118028042884908142228448860c4180290450640c4180290500640b80c), 1)
def d24 : Data := ⟨![[(2, 6), (4, 7), (5, 0), (7, 2), (8, 8)], [(0, 7), (1, 8), (4, 6), (5, 3), (8, 5)], [(1, 4), (3, 8), (6, 6), (7, 0), (8, 2)], [(0, 5), (4, 3), (5, 7), (6, 8), (8, 4)]], ![[[384], [34, 384], [68, 384]], [[34], [34, 384]], [[264], [130, 264]], [[33], [96], [20, 96]]]⟩
def k24 : Cache := ![(recBits% 11 0xf82f014ae95529530a594aa8e518a2d4528950ea18f21e33c2780ca193324640ac1572aa538a694c294330648c815c2b4558a91502985287c0f61e83c0680ce1982c8570aa1001f83e06c0d41a0330640c41802e05a0881001f03806c0d0130240440800f),(recBits% 11 0x3e0fc1781a574a69429852ca554a28d518a2944a8850c788f09e032864cc89902b055cab1552a8538a694c198328648c815c2a8548a714c1ec3c8780d019c328640b21602b04007e0f81e8360680c81883005e0b8110210400780e81c03604c09011),(recBits% 11 0x1f05e07c052ba50a614b295528a394628b512a19429e43c6784f0194326644c81582aa550a714d29632c650c815c2b4558a915029c5307c0f61e83c0680ce198328580ae1582a84007e0f81e03606a0d01882f05a0841001f03a0700d81902604808810),(recBits% 11 0x7c1f81f014ae95529a50a614ba96528a3946a8c516a254428750c790f0994324640ac1562aa550a714b294330658c91902b8568ab1542a05307c0f61e8338660c81642c0570800fc1e83c06c0d41a0320620c01782e0440841001f03c0740d81a02604808810)]
theorem table24 : correct roots z24.1 d24 k24 = true := by decide +kernel
theorem single24 : fast roots z24.1 z24.2 d24 k24 1 = true := by decide +kernel
def q24 := quick z24.1 z24.2 d24 k24 2
theorem step24_0 : (pairRows.take 40).all q24 = true := by decide +kernel
theorem step24_1 : ((pairRows.drop 40).take 40).all q24 = true := by decide +kernel
theorem step24_2 : ((pairRows.drop 40).drop 40).all q24 = true := by decide +kernel
theorem double24 : fast roots z24.1 z24.2 d24 k24 2 = true := by
  change pairRows.all q24 = true
  apply joinRows 40 step24_0
  apply joinRows 40 step24_1
  exact step24_2

theorem tray24 : OddFour.Cells.check roots z24.1 z24.2 d24 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table24 single24 double24
theorem pass24 : certifyFull roots z24.1 z24.2 d24 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray24,by decide +kernel⟩
theorem ready24 : readyFull (base roots) (OddTwo.Small.colour z24.1) z24.2 := wordFull lab tri pass24
def z25 : ℕ × Shade := ((recBits% 11 0xe01c0141a82c9289512624321584b010921142082d031802825008990a142280438630a41441802a050098128240320540a00c), 1)
def d25 : Data := ⟨![[(1, 3), (5, 6), (6, 5), (7, 0), (8, 2)], [(2, 5), (3, 6), (4, 4), (5, 2), (6, 0)], [(1, 6), (3, 4), (4, 2), (6, 7), (8, 8)], [(0, 2), (2, 0), (5, 7), (7, 6), (8, 5)]], ![[[34], [384]], [[20], [20, 34]], [[24], [66], [24, 66]], [[132]]]⟩
def k25 : Cache := ![(recBits% 11 0x3e0bc0d2aa534a14c29652aa514728c516a2543a8650a790f19e032864cc89582ae554aa14e29a52c660cb1942b8560a915029c5287c0f61e83c8780d019c330640b215c2b0550800fc1f03d0780d81a8330620c01782e05a0841001f03a0700d81a02604808810),(recBits% 11 0xf84f07e0bc0f80a574aa9429852ea594aa8e51aa3145a8a512a21432853c4784f0193322640ab9562aa534a594a198328640ac1562a8548a714c2943e07b0f01a0338580ac1542003f07c0d81a8340620c01782d0440800f81d03806c0d0130240440800f),(recBits% 11 0xf83f05e07c052ba554a14c29652aa5146a8c516a254428750a790f11e13c0650c89902ac554aa14e298330658ca1902b8568ac1562a0538a614a1ec3c0680ce1942c8580ac1542003f07c0f01b0350680c41782d0440840f81d03806c0d01902604808810),(recBits% 11 0x3e0bc0f80a574aa94298528a394628b514a2543a863c878cf09e032864cc9191320560ab9562a8538a694c296528660cb192320570ad1542a4540a60f81ec3d0790f01a0330640b21602b84007e0f81e0350680cc190310600b8110210400740e01b02604808810)]
theorem table25 : correct roots z25.1 d25 k25 = true := by decide +kernel
theorem single25 : fast roots z25.1 z25.2 d25 k25 1 = true := by decide +kernel
def q25 := quick z25.1 z25.2 d25 k25 2
theorem step25_0 : (pairRows.take 40).all q25 = true := by decide +kernel
theorem step25_1 : ((pairRows.drop 40).take 40).all q25 = true := by decide +kernel
theorem step25_2 : ((pairRows.drop 40).drop 40).all q25 = true := by decide +kernel
theorem double25 : fast roots z25.1 z25.2 d25 k25 2 = true := by
  change pairRows.all q25 = true
  apply joinRows 40 step25_0
  apply joinRows 40 step25_1
  exact step25_2

theorem tray25 : OddFour.Cells.check roots z25.1 z25.2 d25 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table25 single25 double25
theorem pass25 : certifyFull roots z25.1 z25.2 d25 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray25,by decide +kernel⟩
theorem ready25 : readyFull (base roots) (OddTwo.Small.colour z25.1) z25.2 := wordFull lab tri pass25
def z26 : ℕ × Shade := ((recBits% 11 0x6824929232422544984508190ac34248450520840c608c094128042c500861081882905008c114220310600a8148280340540680c), 4)
def d26 : Data := ⟨![[(0, 6), (3, 8), (4, 0), (7, 3), (8, 2)], [(0, 8), (1, 2), (5, 3), (6, 7), (7, 1)], [(4, 1), (5, 2), (6, 5), (7, 7), (8, 8)], [(1, 1), (2, 8), (3, 6), (4, 2), (8, 3)]], ![[[9], [384]], [[3], [66], [40, 66]], [], [[12]]]⟩
def k26 : Cache := ![(recBits% 11 0x1f03e0295d2aa50a614b29551ca3145a8a512a1d431e43c6788f0994322640ac1572aa550a714d298528660cb194320570ad1562a8548a814e2983e07b0f01a0338650c81642c0560800f81e03606a0d0190310600881082003e0780e01b03404c08810),(recBits% 11 0xf83f05e07c052ca574aa94d2852ea594aa9451aa314528850ea18f21e13c0650c89902b0558aa95429c530658c91902b8568aa1522a05307c0f61e83c8780d019c330650c81642b8560800fc1e83c06c0d0190310600bc170220420800f01d03806c09812),(recBits% 11 0x7c1781f014ae94d28530a594aa9451ca2d4528950ea19429e43c6780ca193322560ab9552a8534a594a19832c650ae15a2b0550a91502943e07b0f41e4340670ca1642b8560800fc1f03d0780d81a0330640c41802f05c0b41102104007c0f01d03806c0c8130240440800f),(recBits% 11 0xf83f05e07c052ba534a14c297528a3946a8c516a254428750ca14f21e33c2780c9191320560ab9562a8538a694c19832c648ae15a2b0558a915029c530a50f81e43c0680cc1902c8570ac1541f83c06c0d4198310600b8168220420800e81b03204808810)]
theorem table26 : correct roots z26.1 d26 k26 = true := by decide +kernel
theorem single26 : fast roots z26.1 z26.2 d26 k26 1 = true := by decide +kernel
def q26 := quick z26.1 z26.2 d26 k26 2
theorem step26_0 : (pairRows.take 40).all q26 = true := by decide +kernel
theorem step26_1 : ((pairRows.drop 40).take 40).all q26 = true := by decide +kernel
theorem step26_2 : ((pairRows.drop 40).drop 40).all q26 = true := by decide +kernel
theorem double26 : fast roots z26.1 z26.2 d26 k26 2 = true := by
  change pairRows.all q26 = true
  apply joinRows 40 step26_0
  apply joinRows 40 step26_1
  exact step26_2

theorem tray26 : OddFour.Cells.check roots z26.1 z26.2 d26 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table26 single26 double26
theorem pass26 : certifyFull roots z26.1 z26.2 d26 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray26,by decide +kernel⟩
theorem ready26 : readyFull (base roots) (OddTwo.Small.colour z26.1) z26.2 := wordFull lab tri pass26
def z27 : ℕ × Shade := ((recBits% 11 0xe01c0141a82d0492524611b22640b010920b40a604a1113214424510a1140228310610a4140228440620c0140260320500700c), 8)
def d27 : Data := ⟨![[(4, 7), (5, 3), (6, 1), (7, 0), (8, 2)], [(0, 6), (3, 0), (4, 2), (7, 7), (8, 5)], [(1, 7), (2, 0), (5, 5), (6, 3), (8, 4)], [(1, 3), (2, 7), (6, 0), (7, 6), (8, 1)]], ![[[96], [384], [80, 384]], [[24], [129], [24, 384]], [[34], [12, 34]], [[66], [384], [5, 66]]]⟩
def k27 : Cache := ![(recBits% 11 0xf82f014ae95529a50a614b295528a394628b514a1d432853c6780ca193322560ab9552a8538a694b294330658ca15c2b4560aa15229c5287c0f61e83c8680ce198328590b015c2003f07c0f01b0350660c81883005e0b81682104007c0f01d0380680c8130240440800f),(recBits% 11 0x7c1781f014ae95528530a594aa9451ca3145a8a512a18f21e33c2780ca193322640ac1572ac554aa14e29a530a58cc194320570ad1582ac550a915029c3e07b0ce194320590b01582003f07c0f01b0350680c81883005e0881081f03c0740e01b03404808810),(recBits% 11 0x1f05e07c052ba554a69429752ca514728d518a2d44a8850ea19429e43c2780c9191320560ab15429c530a58cc196324568ab1522a05287c0f61e83c8780d019c320590ae1582a84007c0f01b0350680cc1802f05c0b4110210400740e01b03204c09010),(recBits% 11 0x7c1781a574aa94d28530a594a28e518a2d44a8750ca14f21e33c2780ca193322640ac1572a8538a58cc196328640ae15a2b0558a91502985287c0f41e43c0680ce198320590b015c2b04007e0f81a8340660c41802f05c0b4110210400700d81902604808810)]
theorem table27 : correct roots z27.1 d27 k27 = true := by decide +kernel
theorem single27 : fast roots z27.1 z27.2 d27 k27 1 = true := by decide +kernel
def q27 := quick z27.1 z27.2 d27 k27 2
theorem step27_0 : (pairRows.take 40).all q27 = true := by decide +kernel
theorem step27_1 : ((pairRows.drop 40).take 40).all q27 = true := by decide +kernel
theorem step27_2 : ((pairRows.drop 40).drop 40).all q27 = true := by decide +kernel
theorem double27 : fast roots z27.1 z27.2 d27 k27 2 = true := by
  change pairRows.all q27 = true
  apply joinRows 40 step27_0
  apply joinRows 40 step27_1
  exact step27_2

theorem tray27 : OddFour.Cells.check roots z27.1 z27.2 d27 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table27 single27 double27
theorem pass27 : certifyFull roots z27.1 z27.2 d27 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray27,by decide +kernel⟩
theorem ready27 : readyFull (base roots) (OddTwo.Small.colour z27.1) z27.2 := wordFull lab tri pass27
def batch : Palette := [z24, z25, z26, z27]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready24
  · exact ready25
  · exact ready26
  · exact ready27
end EFL13M33Three.QuadNine.OddFive.Cells.Y16.B24


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y16.B28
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

def z28 : ℕ × Shade := ((recBits% 11 0xe01a0d4168244989108d91321584b010921142082d03183280448881091402284488810a188290510620a8140250480680b80c), 3)
def d28 : Data := ⟨![[(1, 6), (4, 2), (6, 4), (7, 0), (8, 5)], [(0, 6), (3, 7), (5, 4), (6, 0), (8, 1)], [(0, 5), (2, 1), (3, 0), (4, 7), (8, 6)], [(1, 0), (4, 8), (5, 6), (7, 1), (8, 4)]], ![[[66], [384], [6, 384]], [[40], [17, 40]], [[17], [20], [10, 20]], [[130]]]⟩
def k28 : Cache := ![(recBits% 11 0x7c1780a574aa94d28530a594aa9451ca3145a8950ca14f21e33c2780ca19332055caa95429c534660cb194324640ae15a2b0558a915029c5287c0f61e0340670cc1642b8550800fc1f03c06a0d0198310600bc1702d0440840f81d03806c0d01902604808810),(recBits% 11 0xf83f05e07c052ba554a14c29752ca514728d518a2d45289510a18f21e13c0648c89902b0558aa95429c530a594a196320570ad1542a4540a60f81ec3c0680ce198328590ae1582003f07c0f01b0350680c81883005e0881081f03c0740e01b03404808810),(recBits% 11 0x1f07e0bc0f80a574a69429852ca514728d518a2d45289510a1d431e43c6788f09e0328648c81582ae558a714d29852ca50cc196320570ac1562a8548a814e2983e0790f0198320590ac1001f83c06c0d4198310600b8110210400780e81c03604c09011),(recBits% 11 0xf82f03e0295d2aa50a614b295528a394628750ca14f21e33c0650c91902b055cab1552a8538a694c296330648c815c2b4558a91502985287b0f41e0340670c81642c0570800fc1f03d0780d81a8340660c41802f05c0b41082003e0740e01b03204c08810)]
theorem table28 : correct roots z28.1 d28 k28 = true := by decide +kernel
theorem single28 : fast roots z28.1 z28.2 d28 k28 1 = true := by decide +kernel
def q28 := quick z28.1 z28.2 d28 k28 2
theorem step28_0 : (pairRows.take 40).all q28 = true := by decide +kernel
theorem step28_1 : ((pairRows.drop 40).take 40).all q28 = true := by decide +kernel
theorem step28_2 : ((pairRows.drop 40).drop 40).all q28 = true := by decide +kernel
theorem double28 : fast roots z28.1 z28.2 d28 k28 2 = true := by
  change pairRows.all q28 = true
  apply joinRows 40 step28_0
  apply joinRows 40 step28_1
  exact step28_2

theorem tray28 : OddFour.Cells.check roots z28.1 z28.2 d28 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table28 single28 double28
theorem pass28 : certifyFull roots z28.1 z28.2 d28 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray28,by decide +kernel⟩
theorem ready28 : readyFull (base roots) (OddTwo.Small.colour z28.1) z28.2 := wordFull lab tri pass28
def z29 : ℕ × Shade := ((recBits% 11 0x380700506a0b2422544989108a1032342282103204304604c0141224428840a1140224430620c214c220320620c0150250340640680c), 1)
def d29 : Data := ⟨![[(0, 8), (4, 5), (5, 6), (7, 7), (8, 0)], [(1, 0), (2, 3), (4, 4), (5, 5), (8, 8)], [(0, 7), (1, 8), (3, 0), (6, 3), (7, 4)], [(2, 5), (4, 3), (5, 8), (7, 6), (8, 4)]], ![[[129]], [[20], [20, 34], [20, 66]], [[3], [10], [10, 96]], [[20], [384], [20, 384]]]⟩
def k29 : Cache := ![(recBits% 11 0x1f05e07c052ba554a14c29652aa514728c516a2944a873c8784f0194326648c81582ae558aa95429c534a614a19832c648c815c2b4558aa1522a05307c0f61e0340670cc1642c0570800f81e83c06c0d41a0330640c41802f05c0881081f03c0700d81a02604808810),(recBits% 11 0x1f07e0bc052aa534a14c29752ca514728d518a2d44a8750ca14f21e23c2780ca193322640ac1572a8538a614b198328640ae1582ac548a614a1f03d8790f019c320590b01582a84007e0f81e03606a0cc1883005e0b8168220420800e81c03604c09011),(recBits% 11 0xf82f03e029652ba534a14ba9652aa5146a8c514a2143a863c8788f0994324644c81562aa550a714c294330648c815c2b4560aa15029c5307c0f61e43c0680ce198320590b015c2b04007e0f41a8320620c0170220420800f01d03806809811),(recBits% 11 0xf82f014ae95529530a594aa8e518a2d4528950ea18f21e33c2780ca193324640ab9562aa538a694c296330658c815c2b4558aa1502985287c0f41e0340670b21602b8550800fc1f03d06a0d0198320620c01782e05a0881001f03a0700d81a0260480880f)]
theorem table29 : correct roots z29.1 d29 k29 = true := by decide +kernel
theorem single29 : fast roots z29.1 z29.2 d29 k29 1 = true := by decide +kernel
def q29 := quick z29.1 z29.2 d29 k29 2
theorem step29_0 : (pairRows.take 40).all q29 = true := by decide +kernel
theorem step29_1 : ((pairRows.drop 40).take 40).all q29 = true := by decide +kernel
theorem step29_2 : ((pairRows.drop 40).drop 40).all q29 = true := by decide +kernel
theorem double29 : fast roots z29.1 z29.2 d29 k29 2 = true := by
  change pairRows.all q29 = true
  apply joinRows 40 step29_0
  apply joinRows 40 step29_1
  exact step29_2

theorem tray29 : OddFour.Cells.check roots z29.1 z29.2 d29 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table29 single29 double29
theorem pass29 : certifyFull roots z29.1 z29.2 d29 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray29,by decide +kernel⟩
theorem ready29 : readyFull (base roots) (OddTwo.Small.colour z29.1) z29.2 := wordFull lab tri pass29
def z30 : ℕ × Shade := ((recBits% 11 0x701600a0f12211321640b0960ac042282d031812845048810a2102885008a108144280460880cc1482604a0680c81602a0500680c), 1)
def d30 : Data := ⟨![[(1, 7), (2, 5), (4, 4), (6, 0), (8, 2)], [(0, 2), (1, 0), (2, 4), (6, 7), (8, 6)], [(3, 7), (4, 2), (5, 8), (7, 6), (8, 3)], [(4, 8), (5, 3), (6, 4), (7, 0), (8, 7)]], ![[[66], [66, 264]], [[5], [6], [6, 96]], [], []]⟩
def k30 : Cache := ![(recBits% 11 0x3e0fc1780a574a69429752ca514728d518a2d44a8850ca14f11e13c0650c89902b0558aa14e298330658ca1902b8568ab1522a0538a614a1f03c8780d019c320590b01542003f07c0f01a8340660c41802f05c0b4110210400740e01b02604808810),(recBits% 11 0x7c1f82f03e0295d29a50a614ba9551ca354628a512a21431e43c4784c9191320560aa95429c530a50cc196328648c815c2b4550a915029c5307c0f61e83c0680ce194320590b015c2b04007e0f41e03606a0d01802f05c0840f01d03404c09011),(recBits% 11 0x7c1781f014ae95529530a594a28e516a2944a8750ca14f21e33c0650c91902b055cab1552a8538a694c296528660cb1922b8568ab1542a4540a614a1f03d87a0ce198320590b015c2a84007e0f41b0350680c41782e0440800f81e03a0700d81a0240440800f),(recBits% 11 0x7c1781f014ae94d28530a594aa9451ca3145a8950ca14f21e33c0650c99912b055caa95429c534a594a19832c650c815c2b4550a915029c5287c0f41e4340670cc1642c0570ac1001f83e07a0d81a8340660c81883005e0b8168220420800f81e03806c0d0190260480880f)]
theorem table30 : correct roots z30.1 d30 k30 = true := by decide +kernel
theorem single30 : fast roots z30.1 z30.2 d30 k30 1 = true := by decide +kernel
def q30 := quick z30.1 z30.2 d30 k30 2
theorem step30_0 : (pairRows.take 40).all q30 = true := by decide +kernel
theorem step30_1 : ((pairRows.drop 40).take 40).all q30 = true := by decide +kernel
theorem step30_2 : ((pairRows.drop 40).drop 40).all q30 = true := by decide +kernel
theorem double30 : fast roots z30.1 z30.2 d30 k30 2 = true := by
  change pairRows.all q30 = true
  apply joinRows 40 step30_0
  apply joinRows 40 step30_1
  exact step30_2

theorem tray30 : OddFour.Cells.check roots z30.1 z30.2 d30 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table30 single30 double30
theorem pass30 : certifyFull roots z30.1 z30.2 d30 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray30,by decide +kernel⟩
theorem ready30 : readyFull (base roots) (OddTwo.Small.colour z30.1) z30.2 := wordFull lab tri pass30
def z31 : ℕ × Shade := ((recBits% 11 0x380282d0489512610b235828490820a41282103182302600891081442804488810c214308600a6118228440640c41802a0320500700c), 2)
def d31 : Data := ⟨![[(1, 8), (3, 6), (4, 1), (5, 4), (8, 7)], [(3, 1), (4, 4), (6, 5), (7, 6), (8, 8)], [(0, 8), (1, 0), (2, 3), (6, 6), (8, 5)], [(2, 6), (4, 5), (5, 1), (7, 0), (8, 4)]], ![[[10], [10, 17], [10, 384]], [[384], [68, 384], [80, 384]], [[3], [3, 68]], [[132], [384], [20, 384]]]⟩
def k31 : Cache := ![(recBits% 11 0x3e0fc0f80a574aa9429852ea594aa9451aa3145a8950ea19429e23c2780ca193322640ac1562aa550a714d296330650c815c2b0558a914e2943e07b0f01a0338650b01582a83f07c0f01b0340620c01782d0440841001f03a0700d01902604808810),(recBits% 11 0x7c1781a574aa94a9852aa514728c516a2944a8750a790f19e13c0650c99902b055caa14e29a52c660cb1922b8568ac1562a8548a714c2943e07b0f419c330640b21602b8550800fc1f03d06c0d41a0310600bc170220420800f81e03a0700d81a0260480800f),(recBits% 11 0x1f07e0bc0f80a574aa94d2852ea554a28e51aa3145289510a1d431e43c4784f0194324640ac1552a8538a614a196328648c815c2b4550a914e2983e07b0f21e0340670ca1642c0570ac1001f83d0780d81a8340640c41802f0440840f01d03806809011),(recBits% 11 0xf81f014ae95529a50a614b28e518a2d4528750ca14f21e33c2780ca19232055cab15529c534a594a19832c640ae15a2ac550a91502983e07b0f41e0340670cc1642c0570aa1001f83e07a0d41a0330640c41782e05a0881082003e0740e01a0260480880f)]
theorem table31 : correct roots z31.1 d31 k31 = true := by decide +kernel
theorem single31 : fast roots z31.1 z31.2 d31 k31 1 = true := by decide +kernel
def q31 := quick z31.1 z31.2 d31 k31 2
theorem step31_0 : (pairRows.take 40).all q31 = true := by decide +kernel
theorem step31_1 : ((pairRows.drop 40).take 40).all q31 = true := by decide +kernel
theorem step31_2 : ((pairRows.drop 40).drop 40).all q31 = true := by decide +kernel
theorem double31 : fast roots z31.1 z31.2 d31 k31 2 = true := by
  change pairRows.all q31 = true
  apply joinRows 40 step31_0
  apply joinRows 40 step31_1
  exact step31_2

theorem tray31 : OddFour.Cells.check roots z31.1 z31.2 d31 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table31 single31 double31
theorem pass31 : certifyFull roots z31.1 z31.2 d31 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray31,by decide +kernel⟩
theorem ready31 : readyFull (base roots) (OddTwo.Small.colour z31.1) z31.2 := wordFull lab tri pass31
def batch : Palette := [z28, z29, z30, z31]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready28
  · exact ready29
  · exact ready30
  · exact ready31
end EFL13M33Three.QuadNine.OddFive.Cells.Y16.B28
