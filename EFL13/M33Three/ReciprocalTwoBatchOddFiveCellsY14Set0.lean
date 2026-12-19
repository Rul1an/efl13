module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y14.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 259, 292, 336]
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

def z0 : ℕ × Shade := ((recBits% 11 0xe03a8324a484228430820732264284908a104108190218222641882904140224440850c21802804a09011c190290340640a814), 2)
def d0 : Data := ⟨![[(1, 8), (4, 7), (5, 6), (7, 3), (8, 0)], [(2, 0), (5, 7), (6, 1), (7, 4), (8, 3)], [(0, 6), (3, 8), (4, 4), (6, 5), (8, 1)], [(0, 1), (1, 7), (3, 5), (6, 3), (8, 6)]], ![[[34], [384], [34, 264]], [[96], [132], [5, 96]], [[17]], [[65], [264], [5, 264]]]⟩
def k0 : Cache := ![(recBits% 11 0xf82f034ae95528530a594a28e518a2d44a8750ca14f21e33c2780ac1572ac554a694c296524a414728a330658c91902b8558a91502985287c0f41e0340670cc1902f05d0b81642c0570800fc1f03d0780d81a8340660c01782e05a0881081f03a06c0d019),(recBits% 11 0x1f05e07c052ba554a14c29651ca2d4528950ea19429e43c0560ab95529c534a5949290514660cb1902b4560aa1522a0538a50f61e83c8780d019c3285e0ba1702d85a0b21602b8560aa1001f03d06c0d41a0330640c41802f05c0881082003e0700d81a),(recBits% 11 0x1f07e0bc052ba554a14c29752ca554a28d518a2d4528950ea18f21e13c0560ab15429c530a594a29251ca30cb194320570ad1582ac550a915029c5307c0f61e0338650c81782d85a0b21602003f0780d81a8340640c41802f0440841001f03a0700d81a),(recBits% 11 0xf83f05e07c052ba50a614ba96528a3946a8c512a21431e43c4784f01582ac554aa14e298528a494719832c648ae1582a8548a814e2983e0790f01a0338660ca1782e85a0b21602b8560800fc1e83c06c0d4190310600b81082003c0740d81a)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x701601a85506a049384308190ac258084904a08408608889102144248388910c21442060096114220320620c0150260480600b015), 3)
def d1 : Data := ⟨![[(0, 4), (1, 5), (6, 1), (7, 7), (8, 2)], [(2, 5), (3, 6), (4, 2), (5, 1), (7, 8)], [(2, 2), (3, 8), (5, 6), (6, 0), (8, 5)], [(0, 2), (4, 6), (6, 5), (7, 0), (8, 4)]], ![[[129], [34, 129]], [[24], [24, 132]], [[40]], [[384], [9, 384], [65, 384]]]⟩
def k1 : Cache := ![(recBits% 11 0xf82f03e0295d2aa534a14c29652aa394628a512a18f21e33c2560ab9552a8538a694a292520a30cc196328648c815a2b0550a914e2983e07b0f21e0340670cc1943205e0ba1702d0590b015c2b04007c0f41e03606a0d01883005e0881081e03a0700d81a),(recBits% 11 0x3e0fc1780a594ae9552852ea594aa8d518a2d4528750ca14f21e23c2780ac1572ac554a714d298528a414728c514660ca1902b8558aa15229c530a50f81e0340670ca1742d85a0b21602b0550800fc1f03606a0d0190310600bc1102003e0740e01b),(recBits% 11 0x7c1f81f014ae95528530a5d4b29551ca354628b514a254428750ca14f21e13c0560ab15529c52ca514928e514660c815c2b4558a91502985287c0f61e83c0680cc1942f05d0b81682c8580ae1582a84007e0f81b0350680c81802f05a0881082003e0740e01a),(recBits% 11 0x3e0bc052ba554a69429652aa514728c516a2944a8750c78cf09e02b055caa95429c534a5149290518660ca192320570ad1582ac548a814e2983e07b0f41e0340660c81782e85c0b41642c0570800fc1f03d0780d41a0330640c41802e0440841001f03c0740e01b)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x700e00a8524a4842284303a06c0c640b0d0920640860489111220428840a214228045085108184300500941242282904e06c0b015), 3)
def d2 : Data := ⟨![[(1, 1), (2, 2), (5, 6), (7, 7), (8, 0)], [(0, 1), (4, 5), (6, 8), (7, 6), (8, 2)], [(0, 4), (4, 0), (5, 1), (6, 6), (8, 8)], [(3, 5), (4, 7), (5, 0), (7, 2), (8, 1)]], ![[[130], [5, 130], [96, 130]], [[17], [129], [96, 129]], [[65]], [[40]]]⟩
def k2 : Cache := ![(recBits% 11 0x3e0bc0f80a574a69429852ca514628b512a1d432853c878cf01582ac550a714d29852ca414728c514660c91902b8568ab1522a0530a50f81ec3d0790f01a0338660bc1742d8590b015c2a83f07c0f01b0350680c41802f05c0b4110210400740e019),(recBits% 11 0x7c1781f014aa94d28530a594aa9451ca3145a8a512a1cf19e13c0560ab9552a8538a694a292520a30cc196328648c815c2b4560ab1542a4540a714c1f03d87a0f01a0338660bc1702d0580ae1001f83e07a0f01a8340660c81883005c0881081f03c0740d81a),(recBits% 11 0x7c1f82f03e0295529a50a614ba9652aa3946a8c514a254428750c790f09e02b0558aa95429c530a594a29251c660cb192320570ad1562a4540a60f81ec3d0780d019c3205e0b81682c8580ae1001f83e0780d81a8340660c81802f05c0841001f03c0740d81a),(recBits% 11 0x7c1781f014ae95529530a594aa9451ca2d4528950ea18f21e13c0560ab9562a8538a694c296524a414628a330658ae15a2ac550a91502985287c0f61e8338660c81782e85c0b41642b8550800fc1e8360680cc1883005e0b81102104007c0f01d03806c0d019)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x1c03802a154092508a10c2081d03560a12422841052043064448490820c2885088610a210300510a01282484808e0cc1502804a0600b014), 5)
def d3 : Data := ⟨![[(1, 8), (4, 6), (5, 3), (6, 1), (8, 2)], [(1, 2), (4, 4), (6, 6), (7, 8), (8, 0)], [(0, 0), (2, 6), (3, 3), (6, 7), (8, 1)], [(0, 3), (2, 0), (3, 4), (5, 1), (8, 8)]], ![[[66], [96]], [[130]], [[264]], [[12], [12, 33], [12, 129]]]⟩
def k3 : Cache := ![(recBits% 11 0xf83f03e0295d2aa534a14c29752ca554a28e51aa3145a8950ea19429e43c2558aa95429c52ca494728c514660cb1902b8568ab1522a0530a50f81e83c0680ce1902f05d0b81642c0570800fc1f03d06c0d41a0330600bc1702d0440800f81d03806c0d019),(recBits% 11 0x1f05e07c052ba554a69429852ca554a28e518a2543a8650a790f09e02b055caa94e29a52ca494828a330658c91902b4560ab1522a0538a614a1f03d87a0f01a0338660c81782e85c0b215c2a84007c0f41e03606a0d0198310600bc170220420800f81d03806c0d019),(recBits% 11 0xf83f03e0294d28530a594a28e51aa3145a8a510a1d431e43c4784f01582ac550a714b294524a394619832c640ae15a2b0558a914e2983d8790f01a0338640bc1702d85a0b21602b8560800fc1e03606a0cc190310600b81082003c0740e01b),(recBits% 11 0xf83f05e0695d29a50a614ba96528a3946a8b514a2543a863c4784f01582ae558aa14e29a530a5949290518660c91902b8560aa15229c5307c0f21e0340670cc1782e85c0b61682c0570ac0fc1e03606a0cc190310600b81102003c0740e01b)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y14.B0


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y14.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 259, 292, 336]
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

def z4 : ℕ × Shade := ((recBits% 11 0x701542a830820740c642c8161a1041482504181224440841071442804488810c188308600a4124220310560981281a0320580a814), 5)
def d4 : Data := ⟨![[(3, 0), (4, 3), (5, 6), (7, 2), (8, 7)], [(3, 4), (4, 0), (5, 1), (6, 7), (8, 3)], [(0, 3), (1, 4), (2, 8), (6, 0), (8, 2)], [(1, 0), (2, 3), (5, 7), (6, 4), (8, 8)]], ![[[24], [24, 96]], [[24], [264], [24, 34]], [[65], [18, 65], [65, 384]], [[34], [34, 65], [34, 384]]]⟩
def k4 : Cache := ![(recBits% 11 0x3e0bc0f80a574aa94a9852ca554a28c516a2944a8750c790f09e02b055cab1552a8538a694c296528a494828e518a28cc196324570ad1542a4540a614a1ec3d0680ce1983205e0b81682c8580ae1542003e07a0d81a8340660c41802e0440840f81e03806c0d019),(recBits% 11 0xf83f05e0695d29530a5d4aa9451ca3145a8a512a2143a853c8784f01582ac554aa14e296528a494728c514660cb1922b4558aa1522a05307c0f41a0338660bc1742e05a0b21602a84007e0f81e83606a0d0198310600bc170220420800f81e03a06c0d019),(recBits% 11 0x3e0fc1780a574aa94d28530a5d4aa9451ca354628a512a1d431e23c2780ac1552a8538a614a292518660cb194324640ae15a2b0548a814e1f03d87a0f21e0340670c81742e05a0b21602b85607e0f41e03606a0c81883005e0b81102103c0740e01a),(recBits% 11 0xf82f03e0295d2aa534a14c29752ca514728d516a254428750c790f09e02b0558aa14e29852ca394628a330658c91902b8568a914c2943e07b0f21e0340660c81782e85c0b61642c0570ac1542003f07c0f01a8340660c41802f05c0b4110210400740e019)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x70160092324211421818c85612c158084102a043064488890a21242083104140228318520a0128248460640a41402604a0900c817), 4)
def d5 : Data := ⟨![[(0, 6), (2, 7), (4, 2), (5, 5), (8, 8)], [(0, 2), (1, 8), (3, 5), (6, 1), (7, 6)], [(3, 0), (4, 3), (5, 6), (7, 8), (8, 2)], [(2, 0), (4, 1), (5, 2), (6, 3), (8, 7)]], ![[[5], [20], [20, 264]], [[65], [18, 65], [65, 130]], [[24], [264], [129, 264]], []]⟩
def k5 : Cache := ![(recBits% 11 0x3e0bc0f80a574aa94a9852ea594a28e51aa3145a8a512a2143a863c4784f01582ae558a714d298528a494728c330650c91902b8560ab1542a4538a60f61e43c0680c81782e85b0b21602b04007e0f81e03606a0d0198320620c0178220420780e01b),(recBits% 11 0x3e0fc0f80a574a69429652aa5146a8c514a2143a863c8788f01562aa550a714c294524a30cc192320570ad1582a8548a814e2983e07b0f01a0338650c81742e05a0b21602b8560800fc1e83c06c0d4190310600b8110210400740e01b),(recBits% 11 0x7c1781f014ae94a9852ca554a28e518a2d44a8750a790f09e02b055caa95429c534a614b294524a414728c514660cb1922b8568ab1542a4540a60f81e8340670cc1902f05d0b41642c0570aa1001f83e07a0d81a8340620c01782e0420800f81e03a06c0d019),(recBits% 11 0x1f07e0bc0f80a574aa94d28530a5d4b28e51aa3145a8950ea19429e43c2780ac1562aa530a594a29251ca314519832c640ae15a2ac550a91502983e07b0f41e0340670cc1782e85c0b41642c0570aa1001f83e07a0d81a0330640c01782e05a0881081f03a0700d81a)]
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
def z6 : ℕ × Shade := ((recBits% 11 0x1c03802a149292308e0740c644c85902c1424821032053046008810a21222c420600a2140238320600a4140260340640c015), 0)
def d6 : Data := ⟨![[(1, 2), (4, 5), (6, 3), (7, 8), (8, 7)], [(1, 4), (3, 6), (4, 7), (7, 5), (8, 2)], [(0, 7), (3, 2), (4, 6), (5, 4), (6, 8)], [(0, 3), (2, 8), (5, 7), (6, 2), (8, 1)]], ![[[384]], [], [[9], [17], [9, 66]], [[5], [33], [68]]]⟩
def k6 : Cache := ![(recBits% 11 0x3e07c052aa534a14c29652aa514728c516a2543a8650a790f19e02b055caa95429c534a5949290518a28cc196328648c815c2b0558a915029c530a50f81ec3d0780d019c3205e0ba1702c8570aa1001f83e0780d81a8330620c01782e05a0841001f03a0700d81a),(recBits% 11 0x3e0bc0f80a574aa9429852ca554728c516a2543a853c8788f09e02b055cab1552a8538a694c292520a394628a330658ca1902b8568ac1562a4540a714c2943e07b0f01a0338650c81782e85b0b21602b0550800f81e03606a0d01883005e0881081f03806c0d019),(recBits% 11 0x1f09e0fc1781f014ae95528530a594aa9451ca354628b514a25442863c4784f01572ac554aa14d296528a414728c330650c81582ac550a914e2983e07b0f01a0338650c81782e85b0b41602b04007e0f81e03606a0d01903105e0881082003e0740e01b),(recBits% 11 0x3e0fc1781a574aa9429852ea594a28d518a2d45289510a1d431e43c2780ab15429c530a594a29251ca30cc196324640ae15a2a8540a60f61e83c8780d019c3305e0ba1702d85a0b21602b84007e0f81e03606a0d0198310600bc170220420780e81b)]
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
def z7 : ℕ × Shade := ((recBits% 11 0x1c03506a049292324211c0e818c8990ac2426810c010a212420830a2140224440870c01482804a092118228440640a40c015), 1)
def d7 : Data := ⟨![[(2, 6), (5, 0), (6, 2), (7, 3), (8, 4)], [(2, 3), (3, 7), (5, 2), (6, 8), (8, 6)], [(3, 3), (4, 0), (5, 6), (6, 5), (7, 7)], [(0, 3), (1, 4), (4, 8), (7, 5), (8, 0)]], ![[[68], [384], [68, 384]], [[264], [5, 264], [34, 264]], [[40], [17, 40], [40, 130]], [[130], [17, 130], [33, 130]]]⟩
def k7 : Cache := ![(recBits% 11 0x3e07c052ba554a69429852ca554728c514a2543a8650a790f19e02b055ca714d296528a414628a330658ca1902b8560aa1522a0538a50f81ec3d0790f01a0338660ca1782e85c0b61642c0570ac1541f83e07a0d81a8330640c41802f05a0881082003e0740e01a),(recBits% 11 0xf83f03e0295528530a594aa8e51aa3145a8a512a2143a8650a790f09e02b0558aa94e298528a494728c514660cb1902b8568ab1522985287c0f61e83c0680ce1983285d0b816c2d0590b015c2a84007e0f81b0350640c41802f05a0881082003e0740e01a),(recBits% 11 0x7c1f82f03e029652ba554a54ba9652aa5146a8c514a2143a8650a790f09e02b0558aa14c296528a494728c514660c915c2b4558a91502985287c0f61e8340660c81782e85a0b015c2a84007e0f81e83606a0d0198310600bc1102104007c0f01d03806c0d019),(recBits% 11 0x1f05e07c052ba534a14c295528a314528950ea18f21e33c4784f01572ac554aa14e29a530a514929051c660ca192320570ad1582a4540a60f81ec3c8780d01943205e0ba1682c8580ac1001f83e0780d81a8340640c01782e0440841001e03a0700d81a)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y14.B4


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y14.B8
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 259, 292, 336]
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

def z8 : ℕ × Shade := ((recBits% 11 0x1c03802a049292308a10c2081cc89902c1410819029112144248290414622844888108184300520a21402583204a0680c017), 1)
def d8 : Data := ⟨![[(1, 2), (2, 3), (5, 4), (6, 8), (8, 0)], [(0, 5), (1, 3), (6, 7), (7, 4), (8, 8)], [(4, 6), (5, 3), (6, 4), (7, 8), (8, 5)], [(0, 7), (3, 6), (4, 4), (5, 5), (8, 2)]], ![[[68], [96], [6, 96]], [[65], [384]], [[384], [66, 384]], [[9], [264]]]⟩
def k8 : Cache := ![(recBits% 11 0x7c1f82f014ae95529a50a5d4b29451ca354628b512a2143a8650a784f01582ac538a614b29251ca28cc192320570ad1562a4540a614a1f03d87a0f01a0338660c81782e05b0b015c2b0550800fc1e0350680cc1883005e0b8110210400740d819),(recBits% 11 0x1f05e0295d29a50a614b295528a394628a512a1d431e43c6784f01582ae554aa14e29a528a4948196328648c815c2b4550a915029c5307c0f61e83c0680ce1943205d0b81682c8580ae1582003e07a0f01b0350680c81883005e0b8110210400700d81a),(recBits% 11 0xf82f014ae95529a50a614b295528a394628b514a2543a863c878cf01582ae554aa14e29a52ca494828a330650c815c2b4560aa1522a0538a50f81ec3d0680ce1983285e0b816c2c8580ae1582003f07a0f01b0350680cc190310600bc1702d0420800f81e03a06c0d019),(recBits% 11 0x7c1f82f03e0295d2a530a5d4b295528a3946a8c516a2944a8850e790f11e13c055cab1552a8538a694c294524a414728c330650c815c2b0558a914e2983e07b0f01a0338650bc1742d85a0b21602b04007e0f01b0350680c81802f0440800f81e03a0700d81a)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x1c0750aa0c918450861040c642c81612c15808490520840c814c111021241c50089110184250460880c8180260360580a814), 0)
def d9 : Data := ⟨![[(0, 3), (2, 6), (3, 8), (4, 1), (8, 4)], [(2, 3), (3, 6), (5, 8), (7, 2), (8, 5)], [(0, 2), (1, 6), (4, 3), (6, 7), (7, 1)], [(1, 7), (4, 8), (5, 6), (6, 5), (8, 3)]], ![[[9], [9, 68]], [[12], [384], [12, 384]], [[66], [129]], [[34], [17, 34], [34, 65]]]⟩
def k9 : Cache := ![(recBits% 11 0x7c1f81f014ae94d2852ea594a28e51aa3145a8a512a21439e33c4784f01582ac550a714d29852ca5149290518660c91902b8568ac1562a4540a714c1f03c8780d01983205c0b61682c8570ac1001f83c06c0d4198320600b81102103c0740e01b),(recBits% 11 0xf81f014ae95528530a594aa8c516a2944a8750a790f19e13c0560ab9562aa538a614b294524a414628a330658c815c2b4558a91502985287c0f41e0340670cc1942f05d0b816c2d0580ae1582a83f07c0d81a8340640c41802f05a0881081f03a0700d81a),(recBits% 11 0xf83f05e07c052ca554a69429752ca554a28d518a29442873c8788f09e02ac554aa14e298524a3946196328648c815c2b4550a915029c5307c0f61e4340670ca1902f05d0b41642c0560800fc1f03d0780d81a8340640c41802f05c0881082003c0740d81a),(recBits% 11 0x3e0fc1780a574aa94a9852ea594aa9451ca3145a89510a19429e43c2780ac1562aa550a714c296524a394519832c648c815a2ac548a814c2943e07b0f41e0340670cc1902f05d0b81642b8550800f81e83c06c0d41a0330620c01782e05a0881082003a0700d81a)]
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
def z10 : ℕ × Shade := ((recBits% 11 0x1a8124a48c9084503a06b23584b0108a0a40c81502182222440828a1110214420610c01482884908c0c01502905006c0b014), 2)
def d10 : Data := ⟨![[(0, 1), (3, 5), (4, 8), (6, 6), (7, 3)], [(0, 8), (2, 0), (3, 6), (6, 5), (7, 1)], [(1, 3), (4, 7), (5, 0), (7, 6), (8, 5)], [(1, 5), (2, 4), (4, 0), (6, 7), (8, 3)]], ![[[24]], [[5], [9], [12]], [[384], [10, 384], [24, 384]], [[66], [68], [66, 264]]]⟩
def k10 : Cache := ![(recBits% 11 0xf83f05e07c052ca574aa9429752ca554a28d518a2d4528850ea18f21e23c2780ab1552a8538a614b294524a394619832c650c815c2b4560ab15029c5307b0f01a0328640bc1742d85a0b21602b04007e0f81b0350680c81883005e0881081f03c0740e01b),(recBits% 11 0x3e0fc1780a594ae94d2852ea594a28d518a2d4528850ea18f21e23c2780ac1562a8538a614a29251ca30cc196324640ad1582ac550a915029c5307c0f61e43c0680ce1902f05d0b816c2d0590b015c2b03f0780d81a8330640c4180220420800e81b),(recBits% 11 0x3e07c052ba554a69429852ca554a28e518a2d44a8750a790f19e13c0560ab9562aa538a694b292520a394628a330658c91902b8568ab1522a05307c0f61e8340660c81782e85c0b21602b8550800fc1f03d0780d81a8340620c01702d0440841001f03806c0d019),(recBits% 11 0x7c1f81f014ae95528530a5d4b29451ca354628950ea19429e43c4780ab15429c52ca494728c514660cb194324640ae15a2b0558a814e2985287b0f21e0340670c81782e85b0b21602a84007e0f81e0360680cc1883005c0b4110210400740e01b)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x1c0150aa0c9192108a10c2081ec89902c142482904a08304604c011020c2884508810c214318520a21402484808c110140250480680c815), 7)
def d11 : Data := ⟨![[(1, 4), (3, 2), (5, 0), (6, 8), (7, 3)], [(0, 1), (2, 5), (4, 0), (5, 8), (8, 4)], [(1, 2), (4, 4), (6, 3), (7, 8), (8, 5)], [(2, 8), (3, 6), (5, 1), (6, 2), (8, 0)]], ![[[40], [66], [9, 66]], [[17], [17, 40]], [[18], [18, 384]], [[12], [68]]]⟩
def k11 : Cache := ![(recBits% 11 0x3e0fc1781f014b295d2aa50a5d4b29551aa3145a8850ca14f21e13c0560ab1552a8538a594928e518660cb15c2b4558a91502985287c0f41e0340670cc1943205d0b816c2c8580ae1582a84007e0f01b0350680c01782d0440841001f03a0700d819),(recBits% 11 0x3e0fc1781a574aa94d2852ea594a28e51aa3145a8a512a21431e43c4784f01582ae558a714d296528a414728c328648c815c2b0550a914e2983e0790f01a0338640bc1742d85a0b21602003f0780d81a8340660c41802f05c0881082003c0740e01b),(recBits% 11 0x1f05e07c052ba554a69429852ca514728c516a2543a8650a790f19e13c0560ab9552a8538a694b292520a28cc196328640ad1582ac548a814e2985287c0f41e0340670cc1902f05d0b015c2a84007e0f81e83c06c0d41a0330620c01702d0440841001f03a0700d81a),(recBits% 11 0xf83f03e0295d2aa50a614ba9652aa3946a8c516a294428750ca14f21e13c0560aa94c296528a494728c514660cb1902b8568ab1542a4540a50f81ec3d0680ce1983285e0ba1702d85a0b21602b8560aa0fc1f03606a0c81883005e0b4110210400740d81a)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y14.B8


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y14.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 259, 292, 336]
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

def z12 : ℕ × Shade := ((recBits% 11 0xe039252461140c644c8161212422841049802244288490620a4105088a110214420610c014c25049090114180270320600b014), 7)
def d12 : Data := ⟨![[(1, 4), (2, 2), (4, 6), (5, 8), (7, 1)], [(4, 5), (5, 0), (6, 2), (7, 6), (8, 3)], [(0, 4), (3, 6), (4, 1), (6, 8), (7, 3)], [(0, 6), (1, 8), (2, 0), (6, 3), (8, 2)]], ![[[20], [130], [20, 130]], [], [[9], [24], [24, 68]], [[6], [66], [6, 17]]]⟩
def k12 : Cache := ![(recBits% 11 0x7c1781f014b295d2aa52a5d4b29451aa314428750ca14f11e13c0560ab95629c534a594929051ca3145198328640ae1582ac548a714c2943e07b0f21e0340640bc1742d8590b01541f83e0780d81a8340660c41782e05a0881082003a0700d819),(recBits% 11 0x1f05e07c052ba554a69429852ca554a28e516a2944a8750a790f19e02b055caa95429c52ca5149290518a28cc196320570ad1582a0538a50f61e83c8680ce1983285e0ba1702d8590b01582003f07c0f41e03606a0d0190310600bc1702d0420800f81e03a0700d81a),(recBits% 11 0x7c1781f014b295d2a52ea594aa9451aa3145a8a510a1d431e43c2780ac1562aa538a614a29251ca30cc196328640ae15a2b0558aa15029c5307b0f01a0328640bc1742d85a0b21602b04007e0f01b0350680c81882f0420800f81e03a0700d81a),(recBits% 11 0xf83f05e0295d2aa534a14c29752aa5146a8c514a25442863c8788f09e02b0554aa14e298524a3946196328648c815c2b4560aa15229c5307c0f41e43c0680ce1902f05d0b81682c0570ac1001f83d0780d81a8320620c01782203c0740e01a)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x7004929232421140e81ac89902c158084d04a063024408490820c414820a2142228440870c61482804a092120228310500941201a), 1)
def d13 : Data := ⟨![[(1, 8), (2, 3), (3, 0), (6, 6), (8, 5)], [(0, 5), (3, 7), (4, 6), (7, 0), (8, 8)], [(1, 0), (2, 6), (5, 4), (7, 7), (8, 2)], [(4, 4), (5, 0), (6, 8), (7, 6), (8, 3)]], ![[[66], [66, 264]], [[24], [5, 24], [24, 129]], [[6], [130], [40, 130]], []]⟩
def k13 : Cache := ![(recBits% 11 0x1f07e0bc0f80a574a69429852ea594728d518a2d44a8850ea19429e43c4784f01582ac550a714c29251ca3145198324640ad1582ac548a814e2983e07b0f219c330640bc1742e05b0b21602b8560aa1001f83c06c0d4198310600b4110210400740e019),(recBits% 11 0x7c1781f014ae9552852ca554a28e518a2d4528950ea18f21e33c4784f01582ae558aa95429c534a614b294524a414719832c640ae15a2b0558a814e2983d8780d019c3285e0ba1682c8580ac1001f83e0780d81a8340640c41802f0440841001f03c0740d81a),(recBits% 11 0x1f05e07c052ba534a14c296528a3145a8950ca14f19e13c0560ab9562a8538a694c296524a394628a330658c815c2b4558a91502985287c0f61e83c8780d019c330640bc1702d8580ae1582a83f07c0f01b0350680cc1883005e0b8168220420740e01b),(recBits% 11 0xf82f03e0295d2aa52a614aa9451ca3145a8a512a1d431e43c6780ac1572aa550a694b294524a414628a330650c815c2b4560aa1522a05287c0f61e4340670cc1942f05d0b816c2c8580ae1582003f07c0f41e03606a0d0198320600bc1702d0440841001f03a0700d819)]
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
def z14 : ℕ × Shade := ((recBits% 11 0xd4392308a0740d818c8990ac158084d04a063004488891020a288508a0114220430850c4180290480600ac128240340640b014), 8)
def d14 : Data := ⟨![[(2, 3), (4, 2), (5, 0), (7, 7), (8, 1)], [(2, 0), (3, 2), (5, 4), (6, 3), (7, 1)], [(0, 1), (1, 4), (4, 7), (6, 5), (8, 3)], [(1, 3), (3, 0), (4, 6), (6, 4), (7, 5)]], ![[[384], [20, 384]], [[12], [96]], [[18]], [[24], [66], [24, 66]]]⟩
def k14 : Cache := ![(recBits% 11 0x7c0f80a574aa94d28530a594aa8e518a2944a8750ca14f19e13c0560ab15529c534a594a292520a3945198324640ae15a2ac550a91502985287c0f61e83c0680ce1982e85c0b41642c05507e0f81e83606a0d0198320620c01782e0440841001f03a0700d81a),(recBits% 11 0xf83f05e069652ba50a5d4b29551aa314528850ca14f09e02b0558aa94e29852ca494728a330658c815c2b4558aa1522a0530a50f81ec3d0780d019c3285d0b816c2d0590b015c2b03f07c0d81a8340640c41782d0440841001f03a0700d81a),(recBits% 11 0x3e0fc1781f014ae95528530a5d4b295528a3946a8c514a25442873c8788f09582aa550a714c294524a394619832c648c815c2b0550a915029c5307c0f21e0340670c81782e8590b01582003f07c0f41b0350680c81802f05c0881082003c0740d81a),(recBits% 11 0xf83f05e029652aa50a5d4b295528a354628b50ea19429e43c4784f01582ac554aa14e298524a394628a330658ca1902b4560ab1522a0530a50f61e0340650c81782e85b0b21602a84007e0f81e03606a0d01883005e0881081f03806c0d019)]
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
def z15 : ℕ × Shade := ((recBits% 11 0xd42a8350248c21841031912c34248450820a410819029823004408490820a280450620c21482804908c0ac130240340640a814), 0)
def d15 : Data := ⟨![[(0, 8), (1, 7), (4, 3), (7, 1), (8, 5)], [(2, 8), (3, 7), (4, 1), (7, 2), (8, 6)], [(2, 4), (3, 2), (5, 3), (6, 6), (8, 8)], [(0, 7), (5, 6), (6, 8), (7, 3), (8, 4)]], ![[[130], [5, 130], [17, 130]], [[24], [132], [24, 132]], [[264], [6, 264], [68, 264]], [[129]]]⟩
def k15 : Cache := ![(recBits% 11 0x1f05e07c052ba534a14c296528a314528950ea18f19e23c2780ac1562aa550a714d294524a414728c330650c91902b8568ac1542a4540a714c1f03d8790f019c328640bc1742d0590b01582003f07c0f41e03606a0d01802f05c0881082003c0740e01a),(recBits% 11 0x7c1781f014ae95528530a594728c516a2943a8650a790f19e23c2780ac1572aa538a694c296528a494728c514660cb1902b8568ac1562a8548a814e2985287b0f01a0338650bc16c2d0590b01582a84007e0f81b0350680c41802f05a0841001f03a0700d81a),(recBits% 11 0x1f07e0bc0f80a574a14c29752ca554728d518a2d4528950ea19429e43c2780ac1562aa538a594a29251ca28cc196320570ad1562a4540a614a1f03d0780d019c330650bc1742e05a0b21602b8560800fc1f0350680c81883005e0b41102003e0740e01a),(recBits% 11 0x3e0bc0f80a554a69429852ca554728c516a2944a873c878cf01582ae554aa14e296528a494828c330658ca1902b4560aa1522a05387c0f61e83c0680ce198328640bc1742e05b0b41602b8560800fc1f03d0780d81a8330640c41802f05c0881082003c0740d81a)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y14.B12
