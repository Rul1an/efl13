module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y15.B0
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

def z0 : ℕ × Shade := ((recBits% 11 0x700e00a8528a5041a83306191321586845021823026008810b20a2484888911021830860090118220330520981282402a0500700d), 7)
def d0 : Data := ⟨![[(2, 4), (3, 1), (6, 0), (7, 5), (8, 2)], [(1, 5), (5, 2), (6, 3), (7, 4), (8, 6)], [(0, 8), (4, 6), (5, 0), (6, 5), (8, 1)], [(2, 5), (3, 4), (4, 2), (5, 1), (8, 8)]], ![[[68], [132], [68, 384]], [[34], [384], [10, 384]], [[17], [257]], [[12], [12, 18]]]⟩
def k0 : Cache := ![(recBits% 11 0x7c1781f014228350552ca554728b514a2543a853c878cf09e02b055ca714d296528a414628a2e05b8b616a2b8568ac1562a8548a814e2983e07b0f41e0340670ca1782e85c0b41642b8560aa1001f83e06a0d0190310600bc1681d03806c0d0130240440800f),(recBits% 11 0x7c0f80a1141e83505530a594a28e518a2d44a8750ca14f21e33c0560ab9552a8538a694b292520a28b716c2d0570ad15229c5287c0f61e43c0680ce198328640bc1742e05b0b21602b8560800fc1f03d0780d81a8340620c01782e05a0740e01a03204808810),(recBits% 11 0x1f07e0bc0f80a114194c29752ca554a28e51aa2d4528850ea18f21e13c0558aa95429c530a594928e5185c0b71682b8568ab1542a4540a60f81ec3d0780d019c3205d0b81682c8570800fc1f03d06c0d41a0330640c41802f05c0740e01b03404c09011),(recBits% 11 0x3e0fc1781f0142283d06a0aa614ba9551ca354628b514a2543a8650a790f11e13c0560ab15529a530a594a292520a31451702d85a8ae1582ac550a914e2943e07b0f01a0338650bc16c2d0590b01581f83e06c0d4190310600bc1681d03806c0d0130240440800f)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x701541a8128e0d41983101191320584b0509a09224444841071242404508610a2103085008c0a41402604a0540700c), 6)
def d1 : Data := ⟨![[(1, 8), (2, 4), (5, 3), (6, 2), (8, 0)], [(0, 3), (3, 1), (5, 2), (6, 4), (7, 7)], [(2, 3), (3, 4), (4, 8), (6, 7), (8, 5)], [(3, 7), (4, 5), (5, 1), (7, 3), (8, 2)]], ![[[34], [96], [96, 132]], [[33], [33, 66]], [], [[24]]]⟩
def k1 : Cache := ![(recBits% 11 0x7c1f82f0142283d06a0aa614ba9651ca3145a8850ea19429e13c0560ab15429c530a594928e5185c0b71682b8568a91502985287c0f41e43c0680ce1983205d0b816c2c8580ae1541f83e0780d81a8330620c01782e05a0740d81902604808810),(recBits% 11 0x7c1781f014268450752ea594aa9451aa2d4528850ea18f21e13c0560ab1552a8538a614a29251ca30b816e2d45a0ae1562a8540a60f81ec3c0680ce1983205e0ba1702d85a0b215c2b04007e0f81e03606a0d01883005e0740e01a02604808810),(recBits% 11 0x1f07e0bc0508a0f41a82a9852ea554728d518a2d45289510a1d432853c8788f09e02b0558aa94e29852ca514928c5145b8b616a2b8568ac1542a4538a614a1f03d8780d019c3285e0ba16c2d0590b01542003f07c0d81a8340620c01782d03a0700d81a0240440800f),(recBits% 11 0xf82f03e0284506a0aa614b295528a3145a8a512a1d432853c878cf09e02b055cab1552a8538a694b294524a414728c5145c0b71682b8568ab1542a4540a60f61e8340670c81782e85c0b41642c0570aa1001f83e07a0d81a0330620c01782e03806c0d0190260480880f)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x1c0350aa0d4094706a0cc06808b0908a10416810c118022442483105120218428840c21802984a0900c81802804c0540680c), 0)
def d2 : Data := ⟨![[(0, 8), (3, 7), (6, 1), (7, 6), (8, 4)], [(1, 4), (3, 6), (4, 2), (5, 3), (7, 7)], [(2, 7), (3, 2), (5, 6), (6, 8), (8, 1)], [(1, 7), (4, 6), (5, 2), (7, 5), (8, 3)]], ![[[9], [65], [129]], [[24], [24, 130]], [[36], [36, 66]], [[18], [384], [18, 384]]]⟩
def k2 : Cache := ![(recBits% 11 0x7c1781f0142283d06530a594aa9451ca3145a8950c790f19e13c055caa95429c534a594a2925185c0b716a2d0570ad1582ac550a915029c3e07b0f41e0340670cc1942f05d0b816c2d0590b015c2b04007e0f81e03606a0c81802f03a0700d81a02604808810),(recBits% 11 0xf83f03e0284d08a0f41a82a9652aa5146a8c516a2143a8650a790f11e13c0560ab9562aa538a694b292520a39451702d85a8b415c2b0558a714c2943e0780d019c328640bc1742d8590b01582a84007e0f81e03606a0d01883005e0740e01a03204c08810),(recBits% 11 0x3e0fc1780a1141e83505530a5d4b29551ca3145a8a510a1d432853c8784f01582ac554a714c294524a314516e2d4570ad1562a8548a814c1f03d87a0f01a0330650bc1742e05b0b41642c0570ac1542003f07c0d41a0320620c01782d03a0700d8130240440800f),(recBits% 11 0xf81f0141e8350552ca554a28e518a2d44a8750ca14f21e13c0560ab9562aa550a714d296524a414728a2e05b8b51682b8568ab1522a05307b0f41e0340670cc1902f05c0b21602b8550800f81e83c06c0d41a0330620c01782e05a0740e01a03204808810)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x6a04a194106603322640b0960ac04228410520940e608c091321441882904120228440630a4124240460880a81482804a0580a80c), 3)
def d3 : Data := ⟨![[(2, 7), (4, 6), (6, 2), (7, 4), (8, 8)], [(3, 4), (5, 8), (6, 0), (7, 2), (8, 5)], [(2, 5), (3, 1), (4, 2), (5, 4), (8, 6)], [(3, 6), (4, 0), (5, 2), (7, 1), (8, 7)]], ![[[20], [68], [68, 130]], [[384], [24, 384]], [[20], [36]], [[384], [9, 384], [96, 384]]]⟩
def k3 : Cache := ![(recBits% 11 0xf82f03e0283d06a0aa614b29551ca314528750ca14f21e33c055caa94e296528a494828c2e05b8b616a2b8568ac1562a8548a814e2985287b0f41e0340660bc1742e05a0b21602b8550800fc1f03d06c0d41a0330620c01702d03a0700d8130240440800f),(recBits% 11 0x3e07c0508a0f4194c29652aa514728c516a2944a8750a790f19e02b055caa14e29a52ca494828c5145c0b716c2d0568ac1542a4540a50f81ec3d0680ce1983285e0ba1702d85a0b015c2b0550800fc1e83606a0d01983105e0b80e81c0360680c8130240440800f),(recBits% 11 0x7c1f82f03e0283d06a0aa614ba9652aa354628b514a254428750ca14f11e13c0560ab9562aa538a614b294524a414728c5145c0b615c2b0558a914e2985287c0f61e0340650bc1742d85a0b21602b04007e0f81b0350680c81883005a0700d81a0260480880f),(recBits% 11 0x1f05e0284507a0d4154c29652aa514728c516a2543a8650a790f19e12b055cab1552a8538a694c296528a414728c5145c0b51682b8568ab1542a4540a50f81ec3d0680ce1983205e0ba1702d0590b015c2a84007e0f81a8340660c41802e03a0700d81a0260440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y15.B0
