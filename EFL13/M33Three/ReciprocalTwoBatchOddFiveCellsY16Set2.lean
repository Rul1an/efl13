module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y16.B32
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

def z32 : ℕ × Shade := ((recBits% 11 0x1c058024949192112611323584b050420640a810c114128044485108112220428620c0148220300540a4128240360580a00e), 6)
def d32 : Data := ⟨![[(4, 0), (5, 5), (6, 7), (7, 4), (8, 8)], [(2, 3), (3, 7), (4, 8), (5, 1), (7, 2)], [(1, 0), (4, 7), (5, 8), (7, 3), (8, 1)], [(0, 8), (1, 7), (3, 2), (6, 1), (8, 3)]], ![[[96], [384], [80, 384]], [[12]], [[34], [130], [17, 34]], [[9], [9, 66], [9, 130]]]⟩
def k32 : Cache := ![(recBits% 11 0x3e0bc052aa534a14c29652aa394628b514a25432853c8780ca193322560ab9552a8538a694a19832c650ae15a2b0550a915029c5287c0f61e8340660ca1642c0570ac1001f83e07a0f01b0350680cc190310600bc1702d0420800f81e03a0700d8190260440800f),(recBits% 11 0x3e0fc1781f014b295d2aa50a5d4b295518a2d4528850ea14f21e23c2780ca19332255cab15529c534a614b294330650c815c2b0558a714c2943e07b0f01a0338650b21582a84007c0d81a8340640c41802f0440840f81d03806c0d0130240440800f),(recBits% 11 0x3e0bc0f80a574aa94d28530a594aa8c516a2543a853c878cf09e0328648c81582ae558aa95429c534a614b19832c648ae1562a4540a614a1f03d87a0f01a0338660c81602b85507e0f81e83c06c0d41a0330620bc1702d0440840f81d03806c0d01902604808810),(recBits% 11 0x3e0fc1781f014ae94d28530a5d4b295528a394628a512a21439e43c4784f0192322640ac1552a8538a614a19832c648c815a2b0550a91502983e07b0f21e0340670cc194320590ae1582003d0780d81a8320600b8110210400740e01b03404c09011)]
theorem table32 : correct roots z32.1 d32 k32 = true := by decide +kernel
theorem single32 : fast roots z32.1 z32.2 d32 k32 1 = true := by decide +kernel
def q32 := quick z32.1 z32.2 d32 k32 2
theorem step32_0 : (pairRows.take 40).all q32 = true := by decide +kernel
theorem step32_1 : ((pairRows.drop 40).take 40).all q32 = true := by decide +kernel
theorem step32_2 : ((pairRows.drop 40).drop 40).all q32 = true := by decide +kernel
theorem double32 : fast roots z32.1 z32.2 d32 k32 2 = true := by
  change pairRows.all q32 = true
  apply joinRows 40 step32_0
  apply joinRows 40 step32_1
  exact step32_2

theorem tray32 : OddFour.Cells.check roots z32.1 z32.2 d32 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table32 single32 double32
theorem pass32 : certifyFull roots z32.1 z32.2 d32 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray32,by decide +kernel⟩
theorem ready32 : readyFull (base roots) (OddTwo.Small.colour z32.1) z32.2 := wordFull lab tri pass32
def z33 : ℕ × Shade := ((recBits% 11 0x1c0741a82c9192112210b22640b0960ac0422818c014122642884908114218420630a40c01502904a0900d01802c0540a00f), 1)
def d33 : Data := ⟨![[(2, 0), (5, 2), (6, 4), (7, 6), (8, 7)], [(0, 2), (3, 7), (4, 5), (5, 6), (7, 3)], [(1, 3), (3, 4), (4, 6), (6, 0), (8, 5)], [(1, 2), (2, 6), (4, 3), (5, 8), (8, 0)]], ![[[132], [66, 132]], [[9], [33]], [[10]], []]⟩
def k33 : Cache := ![(recBits% 11 0xf82f03e0295d2aa50a614b28e518a2d44a8650a790f19e032864cc81582ae554a694b294330658ca15c2b4550a915029c5287c0f61e83c8780d019c328590b015c2b04007e0f81e8360680cc190310600bc1702d0440841001f03806c0d0130240440800f),(recBits% 11 0x1f07e0bc0f80a594ae9529752ca5546a8c516a294428750c790f11e13c0650c99912b055cab1552a8538a694c294330650c815c2b0558aa1522983e07b0f01a0338650c81642c0560800fc1f03c06c0d01903005e0881081f03c0740e01b02604808810),(recBits% 11 0xf83f05e07c052ba554a14c29752ca554a28e518a2d44a8850ea14f21e23c2780ca191320560ab1552a8538a614b198328640ae15a2b0540a714c2943e07b0f01a0338640b21582a84007e0f81e03606a0c41802f0420800f81d03806c0d01902604808810),(recBits% 11 0x3e0bc0f80a574aa94a9852ea5946a8c516a254428750ca14f21e23c2780ca193322560ab15429c534a614b194324640ae1582ac548a714c2943e0790f01a0338640b01582a84007e0f81e03606a0d01883005c0b4110210400740e01b03204c08810)]
theorem table33 : correct roots z33.1 d33 k33 = true := by decide +kernel
theorem single33 : fast roots z33.1 z33.2 d33 k33 1 = true := by decide +kernel
def q33 := quick z33.1 z33.2 d33 k33 2
theorem step33_0 : (pairRows.take 40).all q33 = true := by decide +kernel
theorem step33_1 : ((pairRows.drop 40).take 40).all q33 = true := by decide +kernel
theorem step33_2 : ((pairRows.drop 40).drop 40).all q33 = true := by decide +kernel
theorem double33 : fast roots z33.1 z33.2 d33 k33 2 = true := by
  change pairRows.all q33 = true
  apply joinRows 40 step33_0
  apply joinRows 40 step33_1
  exact step33_2

theorem tray33 : OddFour.Cells.check roots z33.1 z33.2 d33 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table33 single33 double33
theorem pass33 : certifyFull roots z33.1 z33.2 d33 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray33,by decide +kernel⟩
theorem ready33 : readyFull (base roots) (OddTwo.Small.colour z33.1) z33.2 := wordFull lab tri pass33
def z34 : ℕ × Shade := ((recBits% 11 0xe03a0d24611420640b0960a0a41282102a0428244c84908146228440840c41482885008e0c41802904c0941201a02c0500700d), 4)
def d34 : Data := ⟨![[(2, 1), (4, 3), (5, 7), (7, 5), (8, 6)], [(0, 2), (1, 1), (2, 6), (5, 3), (8, 7)], [(1, 8), (3, 0), (4, 1), (6, 5), (8, 3)], [(0, 0), (4, 5), (6, 7), (7, 2), (8, 1)]], ![[[20], [20, 264], [20, 384]], [[3], [33], [20, 33]], [[66], [264], [17, 264]], [[80], [33, 80]]]⟩
def k34 : Cache := ![(recBits% 11 0x7c1781f014aa94d28530a594aa8e516a2944a8750a790f19e13c0650c9992320560ab9562aa538a694c294330658c91902b8558aa1522a05307c0f61e83c0680ce1642c0570aa1001f83e06c0d41a0330640c41802e05a0881082003e0740d81a0240440800f),(recBits% 11 0x3e0fc1781f014ae95529a50a614ba95528a354628a512a1d431e43c4784f0194326648c89582ae554aa14e298528660ca192320570ac1542a45387c0f61e83c8780ce194320590b015c2b04007a0f01b0350680c01782e0440840f01d03806809812),(recBits% 11 0x7c1f82f034aa9429852ea594a28e51aa3145a8850ea19429e43c4780ca191320560ab15529852c660cb1942b8560ab1522a0530a50f81ec3c0680ce194320590b01581f83e0780d81a8340620c01782d0440841001f03a06c0d01902604808810),(recBits% 11 0x7c1781f014ae95528530a594aa8e516a2944a8750c790f19e1328640ac1572aa550a714d296528660cb194324640ae15a2b0550a814e2983e07b0f41e0340670c81642c0570800fc1f03d0780d81a0330640c41802e0440841001f03c0740e01b02604808810)]
theorem table34 : correct roots z34.1 d34 k34 = true := by decide +kernel
theorem single34 : fast roots z34.1 z34.2 d34 k34 1 = true := by decide +kernel
def q34 := quick z34.1 z34.2 d34 k34 2
theorem step34_0 : (pairRows.take 40).all q34 = true := by decide +kernel
theorem step34_1 : ((pairRows.drop 40).take 40).all q34 = true := by decide +kernel
theorem step34_2 : ((pairRows.drop 40).drop 40).all q34 = true := by decide +kernel
theorem double34 : fast roots z34.1 z34.2 d34 k34 2 = true := by
  change pairRows.all q34 = true
  apply joinRows 40 step34_0
  apply joinRows 40 step34_1
  exact step34_2

theorem tray34 : OddFour.Cells.check roots z34.1 z34.2 d34 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table34 single34 double34
theorem pass34 : certifyFull roots z34.1 z34.2 d34 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray34,by decide +kernel⟩
theorem ready34 : readyFull (base roots) (OddTwo.Small.colour z34.1) z34.2 := wordFull lab tri pass34
def z35 : ℕ × Shade := ((recBits% 11 0x380b00e00a0f2464844984508591320584b0505204300508a094022444484908114220428620a00c8188300500941201b02c0380680c), 1)
def d35 : Data := ⟨![[(1, 0), (3, 8), (4, 5), (5, 7), (7, 2)], [(0, 5), (1, 6), (3, 2), (6, 0), (7, 8)], [(2, 5), (4, 8), (6, 2), (7, 3), (8, 4)], [(0, 6), (2, 2), (4, 3), (6, 4), (8, 5)]], ![[[34], [40]], [], [], [[5], [68]]]⟩
def k35 : Cache := ![(recBits% 11 0x3e0bc0f80a594ae9552852ea594aa8d518a2d4428750ca14f21e23c2780ca191320560ab9562aa550a714d29852c660ca15c2ac538a614a1f03d8780d019c328640b21602b04007c0f01b0350680c41802f05a0881082003a0700d81a03204c08810),(recBits% 11 0x3e0fc1781f014b295d2852ca554a28d518a294428750c790f11e13c0650c9191320560ab15429c530a50cc192320570ad1582a4540a60f81ec3c8780d019c330650c81642b8560800fc1e83c06c0d4190310600b81082003c0740e01b03404c09011),(recBits% 11 0xf82f03e0295d2aa534a14c29652aa3145a8a512a1d432853c878cf09e032864cc81582ae554a714b294330658ca192320570ad1582ac548a814c2943d87a0f01a0338660b21602b8550800fc1f03d06c0d41a0330640c41782e05a0881082003806c0d0130240440800f),(recBits% 11 0x7c1f82f03e0295d2aa52a614ba96528a394628b514a254428750c790f11e13c0650c89902b0558a714b294330658ca192320568ac1562a8548a814e1f03c8780d019c320590b01582003f07c0f01b0350680cc190310600b8110210400780e81b02604808810)]
theorem table35 : correct roots z35.1 d35 k35 = true := by decide +kernel
theorem single35 : fast roots z35.1 z35.2 d35 k35 1 = true := by decide +kernel
def q35 := quick z35.1 z35.2 d35 k35 2
theorem step35_0 : (pairRows.take 40).all q35 = true := by decide +kernel
theorem step35_1 : ((pairRows.drop 40).take 40).all q35 = true := by decide +kernel
theorem step35_2 : ((pairRows.drop 40).drop 40).all q35 = true := by decide +kernel
theorem double35 : fast roots z35.1 z35.2 d35 k35 2 = true := by
  change pairRows.all q35 = true
  apply joinRows 40 step35_0
  apply joinRows 40 step35_1
  exact step35_2

theorem tray35 : OddFour.Cells.check roots z35.1 z35.2 d35 = true :=
  check_ok (by decide +kernel) (by decide +kernel) table35 single35 double35
theorem pass35 : certifyFull roots z35.1 z35.2 d35 = true := by
  unfold certifyFull
  exact Bool.and_eq_true_iff.mpr ⟨tray35,by decide +kernel⟩
theorem ready35 : readyFull (base roots) (OddTwo.Small.colour z35.1) z35.2 := wordFull lab tri pass35
def batch : Palette := [z32, z33, z34, z35]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ready32
  · exact ready33
  · exact ready34
  · exact ready35
end EFL13M33Three.QuadNine.OddFive.Cells.Y16.B32
