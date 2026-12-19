module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y15.B4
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

def z4 : ℕ × Shade := ((recBits% 11 0x701601a855025141a8330620232342284104205304604c01112142484808910a210308600a4128248470600981282402c0540700c), 4)
def d4 : Data := ⟨![[(1, 3), (5, 8), (6, 1), (7, 7), (8, 2)], [(3, 5), (4, 7), (5, 1), (6, 6), (8, 3)], [(1, 8), (3, 6), (6, 3), (7, 5), (8, 0)], [(2, 0), (3, 2), (4, 1), (5, 6), (8, 8)]], ![[[34], [96], [130]], [[24], [96], [24, 96]], [[10], [384], [10, 132]], [[12], [12, 384]]]⟩
def k4 : Cache := ![(recBits% 11 0xf82f03e0284506a0aa614b29551ca2d43a8650a790f01572aa550a714d296524a414628a2e05b8b61682b4560a915029c3e07b0f41e4340670cc1943205e0ba1702d8590b015c2a84007e0f41e03606a0d01983105e0b81681d03806c0d01902604808810),(recBits% 11 0x7c1781f014228350552ea594aa9451ca3545a8a512a2143a8650a790f01582ac554aa14e29852ca514928e518a28b816e2d4570ad1562a8540a614a1ec3d0680ce1983205e0b81682c8580ae1542003f07a0d81a8340660c41802f03a06c0d01902604808810),(recBits% 11 0x7c1780a1141e83505530a554a28e518a2d44a8750ca14f21e33c2780ac1572aa550a714d296520a31451702d85a8b415c2b4560ab1522a0530a50f81ec3c0680ce198328640bc1742e0590b015c2b04007e0f81e0350680c41802f05a0740e01b03204c08810),(recBits% 11 0xf82f03e0284506a0aa614ba9652aa3946a8b514a254428750a790f11e13c0560ab95629c534a614b294524a414728c2e05b0b515c2b0550a914e2985287c0f61e0340670ca1782d85a0b01582a84007e0d81a8340620c01782d03a06c0d0130240440800f)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x1c0350aa04a08350660c407644b0960a1142082cc191222242482904124218420620c2180280490901181502804c0940a80c), 6)
def d5 : Data := ⟨![[(0, 7), (3, 3), (4, 2), (6, 1), (8, 0)], [(2, 8), (3, 2), (6, 7), (7, 1), (8, 4)], [(1, 4), (3, 8), (5, 7), (7, 5), (8, 3)], [(2, 5), (4, 8), (5, 3), (6, 0), (7, 7)]], ![[[24], [65], [65, 384]], [[384], [96, 384]], [[10], [130]], [[96], [132], [96, 132]]]⟩
def k5 : Cache := ![(recBits% 11 0x3e0fc0f80a1141e8329852ea594a28e51aa3145a8a510a1d431e43c4784f01582ac554aa14e296528a49471702dc5b0b51682b4560ab1542a4540a714c1f03d8680ca1902f05d0b41642c05607e0f81e03606a0d0190310600bc0e81c03404c08810),(recBits% 11 0x7c1780a1141e8329852ca554728c516a2543a8650a790f19e12b055caa94e29a528a494828c5145b8b616a2b8568ac1562a8548a814e2985287c0f61e0340660ca1782e85c0b61682c0570ac1542003f07c0d81a8340640c41802f05a0740e01b0260440800f),(recBits% 11 0x7c1781f0142283d0552ca554a28e518a2543a8650a790f19e02b055cab1552a8538a694c296520a394628a2e05b8b515c2b4558a914c2943e07b0f01a0338660ca1902e85c0b61642c0570ac1001f83e0780d81a0310600bc1681d03806c0d01902604808810),(recBits% 11 0x3e0fc1781f0142684507a0aa5d4aa8d518a2943a8650a790f01582ac554a714c296528a494628a2e05b8b515c2ac550a91502983d87a0f01a0338660bc1742d0590b015c2a84007c0f41b0350680cc1883005e0b81681d03806c0d0130240440800f)]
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
def z6 : ℕ × Shade := ((recBits% 11 0x1a8550650c1b80b011902c242282904a0840c810c11813004488810920c228440870c6144280440640a41401602a0500700d), 2)
def d6 : Data := ⟨![[(4, 5), (5, 1), (6, 8), (7, 6), (8, 7)], [(1, 1), (3, 7), (5, 6), (7, 8), (8, 5)], [(2, 6), (3, 5), (4, 7), (5, 3), (8, 1)], [(2, 1), (3, 6), (6, 0), (7, 3), (8, 4)]], ![[[96], [96, 129]], [[34], [130], [24, 34]], [[20]], [[12], [384], [12, 384]]]⟩
def k6 : Cache := ![(recBits% 11 0xf82f03e0284507a0d4154c29652aa514628b514a2543a863c6780ac1572aa538a694b294524a414628a2e05b8b61682b8568ac1522a05287c0f61e4340670cc1942f05d0b816c2c8580ae1001f83e07a0f01b0350680cc190310600bc1702d03806c0d0190260440800f),(recBits% 11 0x3e0bc0f80a1141e83505530a594aa9451ca3143a8650a790f19e02ae558aa95429c534a614b292520a394628a2e05b8b51682b4558a914c2943e07a0f01a0338660ca1902f05d0b816c2c8580ae1582003f07c0f01b0350680c41802f05a0740e01b03204c09010),(recBits% 11 0x7c1f82f03e0283d06a0aa614ba9652aa3946a8b514a254428750a790f09e02b055cab14e29a530a594a292520a394628a2e05b0b515c2b0550a914e2985287c0f61e0340650bc1742d85a0b01582a84007e0f81b0340640c41802f05a0740e01a02604808810),(recBits% 11 0x7c0f80a0f41a82a9852ca554728c516a2944a8750ca14f21e33c2780ac1572aa538a694b294520a31451702dc5a8ae15a2b0558aa1522a0538a614a1f03d87a0f01a0330650bc1742d85a0b21602b85607e0f81b0340640c41802d03a0700d81a0260480880f)]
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
def z7 : ℕ × Shade := ((recBits% 11 0xe02c0350aa0d409450660c404642b096020840e604c011320c2444588610a210318500940c8188300540a41282402c0540700c), 3)
def d7 : Data := ⟨![[(1, 7), (2, 4), (5, 1), (6, 6), (8, 0)], [(3, 5), (5, 6), (6, 1), (7, 7), (8, 2)], [(1, 2), (3, 0), (6, 5), (7, 4), (8, 8)], [(0, 2), (3, 1), (4, 6), (5, 0), (8, 5)]], ![[[66], [20, 66], [36, 66]], [[384]], [[66], [66, 129], [66, 384]], [[17], [257]]]⟩
def k7 : Cache := ![(recBits% 11 0x7c1781f014228350552ea594a28e51aa2d44a8850ea19429e43c2780ac1562a8530a594928e5145c0b71682b8568ab1522a05307c0f61e83c8780d019c3205e0ba1702c0570ac1542003f07c0d81a0330620c01782e05a0740d81902604808810),(recBits% 11 0xf82f0142283505530a594aa9451ca2d4528950ea19429e43c6780ac1572aa550a714d296528a494828c5145b8b61682b8568ac1542a4538a50f81ec3d0790d019c328640bc1742e05b0b41642c0570ac1542003e07a0d81a8340620c01782e03a0700d81902604808810),(recBits% 11 0x7c1781f0142283d06a0aa614b29451ca3145a8750ca14f21e33c2780ab9552a8538a694928c5145c0b716c2d4568ac1562a4540a714c2943d87a0f01a0338660ca1902f05c0b61642c0570aa1001f83e0780d81a8340620c01782d03a0700d81a03204c09010),(recBits% 11 0x1f07e07c0508a0ea614b295528a3946a8c514a254428750c790f11e13c0560ab9562aa550a714c296528a494828e5185c0b616a2b8560ab1542a4538a60f81ec3c0680ce1902f05d0b61682c8560800fc1f03c06c0d4190310600bc0e81c03404808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y15.B4
