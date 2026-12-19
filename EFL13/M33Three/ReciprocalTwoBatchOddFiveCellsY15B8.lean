module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y15.B8
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 262, 296, 336]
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

def z8 : ℕ × Shade := ((recBits% 11 0x1c03802a14a294106e03405808c8509211414825042043004288410620a24848890112220438620c21802884808a1101902a0520580a00e), 7)
def d8 : Data := ⟨![[(0, 2), (3, 1), (5, 6), (7, 4), (8, 0)], [(2, 1), (3, 8), (5, 2), (6, 3), (8, 6)], [(2, 3), (4, 8), (5, 4), (7, 5), (8, 2)], [(1, 0), (3, 3), (4, 6), (6, 8), (8, 1)]], ![[[9], [129], [9, 132]], [[96], [10, 96]], [[20], [384], [33, 384]], [[10], [18], [10, 96]]]⟩
def k8 : Cache := ![(recBits% 11 0x1f05e07c0508a0f4194c295528a394628b514a25439e43c6780ab9562aa550a714d29852ca51492905185c0b716a2d0570ad1562a8548a814c1f03d87a0f01a0338660ca1782e85c0b41642c0570ac1001f03c06c0d41903005e0740e01b03404c08810),(recBits% 11 0x7c1781f0142283d06a0aa5d4b29551ca354628b514a254428750c790f09582ac554a714c296528a394628a2e05b8b515c2ac550a91502943e07b0f41e0340670ca1782e85c0b61642b8560aa1001f83e06a0d0190310600bc1681d03806c0d0130240440800f),(recBits% 11 0x1f05e0684507a0d4154c29652aa394628b514a2543a8650a790f19e13c0560ab9562aa538a614b294524a414728c5145c0b716a2b8568ab1522a05287c0f61e83c0670cc1782e85c0b41642c0570800fc1e83606a0d0198320620c01782e05a0740d81a0260480800f),(recBits% 11 0xf83f05e0284507a0d4154c29752aa514728d518a2d4428750ca14f11e13c0560ab15529c530a594928c5145c0b716c2d45a0ae15a2b0548a714c2943e07b0f01a0338650c81742d8590b01542003f07c0f01b0350620c01781d03806c0d01902604808810)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x701601c0150651c1a83301960ac042082d032043046008990a2082484889010c214310610a4140240320540a0128150280380680c), 1)
def d9 : Data := ⟨![[(1, 2), (3, 7), (6, 3), (7, 6), (8, 0)], [(1, 3), (4, 7), (5, 2), (7, 4), (8, 5)], [(2, 0), (3, 3), (4, 4), (6, 7), (7, 2)], [(2, 2), (4, 8), (5, 4), (6, 6), (8, 3)]], ![[[384], [66, 384]], [[384], [34, 384]], [[12], [12, 384]], [[68], [68, 257]]]⟩
def k9 : Cache := ![(recBits% 11 0x1f05e0284507a0d4154c29652aa514728c516a2543a8650a790f19e13c0560ab9552a8538a694b292520a31451702dc5b0b415a2b0558a914e2985287c0f41e0340670cc1943205e0ba1702d8580ae1582a84007e0f81e03606a0d01883005e0740e01a03204c09011),(recBits% 11 0xf82f0141e83505530a594aa9451ca3145a8750ca14f19e13c0560ab9562aa550a714c296524a414728c5145c0b71682b8568ab1522a0530a50f81ec3d0780ce1983205e0ba1702c8580ae1542003e07a0f01a8340660c41802e05a0740e01b03404c09011),(recBits% 11 0xf82f03e0284d08a0d4154ba9652aa354628b514a2143a8650a790f11e13c0560ab15529c52ca514928e518a28b816c2d4570ad1582ac548a814e2985287c0f61e0340670ca1782e85b0b41642c0560800fc1b0350680c81802f05a0740e01b0260440800f),(recBits% 11 0x1f07e0bc0f80a1141a82a9852ea594aa8e51aa3145289510a1d432853c8784f01582ac538a594a29251ca31451702dc5a8ae15a2ac550a914c2943e07a0f01a0338660bc1742e05a0b21602b8550800fc1e83606a0d0198320620c01782e03806c0d0130240440800f)]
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
def z10 : ℕ × Shade := ((recBits% 11 0xe02a8328e0c405808c85902c25828290420640a810c1180226428831051242444808910c1802904a0921201903104a0580a00f), 5)
def d10 : Data := ⟨![[(1, 3), (5, 0), (6, 1), (7, 8), (8, 7)], [(0, 1), (1, 6), (2, 3), (4, 8), (7, 2)], [(2, 2), (3, 7), (5, 3), (6, 0), (8, 6)], [(3, 4), (4, 3), (6, 7), (7, 1), (8, 0)]], ![[], [[3], [3, 132]], [[12], [36], [36, 65]], [[24], [384], [18, 384]]]⟩
def k10 : Cache := ![(recBits% 11 0x3e0bc0f80a1141e8329852ca514728c516a1d432853c878cf01582aa550a714d296524a414628a2dc5b0b415c2b4560a915029c5287c0f61e43c0680ce198328640ba1702d8590b015c2a84007e0f81e83c06c0d41a0310600bc1702d03a0700d81a03204c08810),(recBits% 11 0xf83f05e07c0509a114194ba95528a354628a510a1d431e43c6788f09e02b0554aa14e29a530a514929051c5c0b716a2d0568ac1542a4540a714c1f03d0790d01943205e0b81682c8570ac1001f83c06c0d41a0320600bc1701d03806809811),(recBits% 11 0x7c1f82f03e0284506a0aa614b29551ca354628b514a254428750a790f09e02b0558aa94e29852ca514728c5145c0b715c2b4558a91502985287c0f61e83c0680ce1983285e0ba1702d0590ae1582a83f07c0d81a0320620c01781d03806c0d0130240440800f),(recBits% 11 0x3e0bc0d08a0f4154b295528a394628b514a25432853c878cf09e02b055caa95429c534a5949290518a28b816e2d45a0ae15a2b0558aa1522a0538a60f81e8340670cc1782e85a0b015c2a84007e0f81e8350680cc1883005e0b80e81c0360680c8130240440800f)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x701d42a812860d41983101a02b2058484908a05408608c09802224408510920a224440840c2180280490660a81402604a0900b00f), 1)
def d11 : Data := ⟨![[(2, 5), (3, 0), (4, 6), (7, 2), (8, 4)], [(1, 4), (2, 2), (5, 6), (6, 8), (7, 5)], [(0, 5), (4, 7), (5, 8), (6, 4), (8, 3)], [(3, 6), (4, 8), (5, 5), (7, 7), (8, 0)]], ![[[132]], [[66], [132], [3, 132]], [[96], [96, 129], [96, 257]], [[384], [10, 384]]]⟩
def k11 : Cache := ![(recBits% 11 0x3e0bc0f80a1141a82a9852aa394628a512a1d432853c878cf11e13c0560ab9562aa538a694b294524a394628a2e05b8b615c2b4560ab1542a4540a714c2943e07b0f01a0338650bc16c2d0590b01542003f07c0d81a8340620c01782d03806c0d0130240440800f),(recBits% 11 0x3e0bc0f80a134228350552ea5146a8c516a2143a8650a790f09e02b0558aa14e296524a39451702dc5a0ae15a2ac548a814c2943e07b0f41e43c0680ce1983205e0ba1702c8580ae1582a84007c0f01a8340660c41802f05c0b40e81c03604c08810),(recBits% 11 0x1f07e07c0508a0f4194c29752ca554a28e51aa3145a8a510a1d431e43c0558aa95429c530a594a29251ca30b816e2d45a0ad1562a8548a814c1ec3d0780d019c330640bc1742e05a0b21602b84007e0f41e03606a0d0198310600bc0e81b03404c09010),(recBits% 11 0x3e0bc0508a0f4194c29652aa3145a8a512a1d432853c8784f01582ae558aa95429c534a614b292520a394628a2dc5a8b415c2b4558aa1522a0530a50f81ec3d0680ce1983205e0ba1702d0580ae1542003f07c0d81a8330620bc1701d03806c0d0190260480880f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y15.B8
