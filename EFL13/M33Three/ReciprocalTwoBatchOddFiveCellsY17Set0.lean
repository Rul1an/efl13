module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y17.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 280, 292, 322]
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

def z0 : ℕ × Shade := ((recBits% 11 0x380b00e00a1324230c6080d015912c258084508207304604a19122224408310414222843085108128248460640c01502905006c0a80c), 7)
def d0 : Data := ⟨![[(2, 4), (4, 2), (5, 3), (7, 6), (8, 8)], [(1, 5), (3, 6), (4, 1), (5, 0), (6, 3)], [(1, 3), (2, 6), (3, 1), (6, 0), (8, 5)], [(0, 3), (3, 8), (6, 1), (7, 2), (8, 0)]], ![[[132], [80, 132]], [[18], [96], [3, 96]], [[12], [12, 130]], [[9], [129]]]⟩
def k0 : Cache := ![(recBits% 11 0x7c1781f0141e83505530a554728c516a2943a8650a790f09e0326648c81582ae558aa94929051ca314519832c640ae15a2ac548a814c294340670cc1782e05a0b21602b84007e0f81e83606a0d0198320620c01782e05a0841001f03a0700d8130240440800f),(recBits% 11 0xf84f07e0bc0f80a1342283d0552ea594aa9451ca3145a89510a1d432853c4780c999132055cab1552a8520a3946198328640ae1582ac548a714c294340650c81782e8590b01582a84007e0f81b0350680c41782d0440841001f03a0700d81a03204c09010),(recBits% 11 0xf83f05e07c0508a0f4154c29752ca394628b512a2143a8650a790f11e0328648c89902b0558aa14728c514660cb192320570ad1582ac548a814e298528680cc1902f05d0b81642c0570ac1541f83c06c0d41983105c0b4110210400740e01b03204c09010),(recBits% 11 0xf82f03e0284507a0ca614b295518a2d4528950e790f19e13c0650c99902b055caa954292520a30cc194320570ad1582ac550a915029c530670cc1943205e0ba1702d85a0b21602b8560800fc1f03c06c0d41a0320600bc110210400780e81b03404c09010)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x701600a132423146180ec8d60ac042484505209410810c11422825008891020c4104508910a148250480620a01301602a0500680c), 6)
def d1 : Data := ⟨![[(2, 8), (4, 2), (5, 5), (6, 1), (8, 0)], [(1, 4), (2, 5), (3, 3), (5, 8), (8, 7)], [(1, 8), (3, 5), (5, 7), (7, 2), (8, 4)], [(3, 7), (4, 8), (6, 0), (7, 4), (8, 3)]], ![[], [], [[130], [384], [9, 130]], [[80], [80, 384]]]⟩
def k1 : Cache := ![(recBits% 11 0x7c1f81f0142283d06530a5d4b29551ca354628b514a2543a8650a790f09e0328648c81582ac554a494628a32c648c815c2b4558aa1522a0528680ce1982f05d0b41602b8550800fc1f0360680cc190310600bc1702d0420800f81d03806c0d0130240440800f),(recBits% 11 0x3e0fc1780a0f41a82a9852ea594a28d518a2d44a8850ea19429e43c4784c9992322640ac1572a8524a414728a330648c815c2b0558a914e298528680ce1982f05d0b81642c0570ac1542003f0780d81a8330620c0170220420800e01b03204c09010),(recBits% 11 0xf82f0142283d06530a594aa9451ca2d44a8750ca14f19e13c0650c9991320560ab9562aa550a494828e514660cb1902b8568ab152298528670cc1943205e0ba1702c8580ae1582a84007c0f01b0350680c01782d0440841001f03a0700d01902604808810),(recBits% 11 0x3e0bc0f80a1141e82a9852ca554a28e518a2d44a8750ca14f21e13c0650c99572aa550a494828c514660cb1922b8568ac1562a8548a814e298528680cc1902f05d0b81682c8580aa1001f83e07a0d81a8340660c41782e0440840f81e03a0700d81a0240440800f)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x380e8550892301a02b2258084908a1041482502a042825008911120a2885088a112220430520a0128230450880c0158260480640c017), 0)
def d2 : Data := ⟨![[(3, 7), (4, 6), (5, 3), (7, 2), (8, 1)], [(2, 4), (3, 2), (6, 8), (7, 5), (8, 3)], [(0, 1), (4, 8), (5, 5), (6, 7), (8, 4)], [(3, 3), (4, 2), (5, 8), (6, 1), (8, 7)]], ![[[40], [40, 384]], [[384], [12, 384]], [[17], [33], [33, 80]], [[80], [34, 80], [80, 384]]]⟩
def k2 : Cache := ![(recBits% 11 0x3e0bc0f80a1141e82a9852ca554728c514a25432853c878cf09e032864cc81582ae558aa14928e518a28cc1962b8568ab1522a0530a50d019c330640bc1742e05a0b21602b83f07c0f41b0350680cc1883005e0b81102103e0780e81c0360680c8130240440800f),(recBits% 11 0x7c0f80a1141e83505530a594aa8e518a2d4528750ca14f21e33c2780c9991320560ab955292520a28cc196328640ae15a2b0558aa1522a0538a60d01983285e0ba1702d8590b015c2b0550800fc1f03606a0c81882f05a0841001f03a0700d0130240440800f),(recBits% 11 0x1f07e0bc0508a0f4194c29652aa514728d518a2d45289510a1d431e43c2780ca192320560ab1552a8524a394619832c648c815c2ac550a814c1a0338640ba1702d0590ae1001f83e07a0d81a8340640c41802e0440841001f03c0740e01b02604808810),(recBits% 11 0x1f07e07c0508a0f41a82a9752ca554a28e51aa3145a8a512a2143a863c8784f0194324560ab1552a8524a394519832c648ad1562a8548a814c294340670cc1902f05d0b81682c0570aa1001f03d06c0d4198310600bc170220420800f81d0380680c8130240440800f)]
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
def z3 : ℕ × Shade := ((recBits% 11 0xe0392524230405642b0960a0a410810c01422825008911120e288458851081442804a0640c4180290500981281902c0380680c), 1)
def d3 : Data := ⟨![[(3, 5), (4, 2), (5, 7), (7, 4), (8, 3)], [(0, 5), (4, 8), (5, 0), (6, 4), (8, 6)], [(1, 6), (3, 0), (6, 5), (7, 3), (8, 4)], [(3, 8), (4, 5), (5, 2), (6, 3), (7, 7)]], ![[[40], [20, 40], [40, 257]], [[17], [65], [17, 68]], [[10], [130], [40, 130]], [[80], [34, 80], [40, 80]]]⟩
def k3 : Cache := ![(recBits% 11 0x3e0bc0f80a1141e82a9852ca554a28e518a2d44a8750ca14f21e33c2780ca193320560ab9562aa550a494828e518a28cc1922b8568ab1542a0530a50ce1983205e0b81682c8580ae1542003f07a0d41a0330620c01782e0440841001e03a06c0d0190260480800f),(recBits% 11 0x1f07e0bc0508a0f4194c29752aa514728d518a2d44a8850ea18f21e13c0650c91902ac554aa14928e330648c815c2b4550a9150298340670cc1902f05c0b41642c04007e0f81e83c06c0d41a0330640c01782e0440841001f03c0740d81a02604808810),(recBits% 11 0x7c1781f0142283d06a0aa614b29451ca2d44a8750ca14f21e33c2780ca193322640ac1572aa524a414628a32c650c815c2b4560ab15229c530a50d0198328640ba1702d8590b015c2a84007e0f81e0360680c41802f0440841001f03806c0d01902604808810),(recBits% 11 0xf83f05e0684d08a0d4154ba9652aa5146a8c514a2143a8650a790f09e0324640ac1562aa550a494728c330658c915c2b4558a914c294340660c81782e85c0b41642c0570aa0fc1f03d06c0d0198310600bc1702204207c0f01d03806c0d0190240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y17.B0


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y17.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 280, 292, 322]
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

def z4 : ℕ × Shade := ((recBits% 11 0x380b00e00a1324a02c04642c81612c042484504205300508a091320c2844508910e1402584608a110190310600a8140240320600b014), 1)
def d4 : Data := ⟨![[(2, 2), (4, 3), (6, 7), (7, 0), (8, 5)], [(1, 4), (2, 0), (4, 2), (5, 7), (8, 6)], [(1, 7), (3, 8), (4, 4), (5, 3), (6, 0)], [(0, 6), (3, 4), (5, 0), (6, 5), (7, 8)]], ![[[384], [6, 384]], [[34]], [[18]], [[33], [65], [10, 33]]]⟩
def k4 : Cache := ![(recBits% 11 0x3e07c0508a0f4154c29652aa394628b514a2543a863c878cf09e032864cc81582ae554a494828c514660cb194324570ad1582ac550a915029c530a50d019c3305e0ba1702d0590b01542003f07a0d41a0330640c41802f05c0b4110210400700d81a0260440800f),(recBits% 11 0xf82f03e0284507a0d4154ba96528a3946a8c516a254428650a790f11e13c064cc89902b055cab154292520a3946198324640ac1562a4538a614a1a0338640bc1742d8590ac1542003e0780d81a8340660c41802f05c0b4110210400740e01b03204c09011),(recBits% 11 0xf84f07e0bc0d09a0f41a82a9852ea594aa9451ca354628b512a2143a8650a788f09e0326644c81572ac550a414628a330650c815c2b0558a914e294340670ca1902f05d0b21602b04007e0f81b0350680c41802f05a0881001f03a0700d81a03204808810),(recBits% 11 0x3e0fc1781f0142684507a0ca5d4b29551aa3145a8a510a1d431e43c2780ca192322558aa95429251c660cb1902b8568ab150298340670cc1943205d0b816c2d0590b015c2b04007e0f81e0360680c81883005e0881082003e0780e81b03404c09010)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x700509925246484628c301d90b2042682904206306508a010620a410510a011421842850094124240450880c81281a0320580a00c), 0)
def d5 : Data := ⟨![[(3, 8), (4, 2), (6, 1), (7, 6), (8, 3)], [(2, 2), (5, 3), (6, 6), (7, 7), (8, 5)], [(1, 3), (3, 7), (4, 8), (5, 2), (8, 4)], [(1, 8), (2, 3), (3, 1), (6, 4), (7, 2)]], ![[[384], [9, 384]], [], [[18], [34]], [[12], [132], [12, 130]]]⟩
def k5 : Cache := ![(recBits% 11 0xf81f0142283d06530a594aa8e518a2d4528950ea19429e43c6784ca193320560ab9552a8524a414628a330658ca1922b8568ac1562a8548a714c294340670c81782e85c0b41602b8550800fc1f03d06c0d41a0330620c01782204007c0f01d03806c0d0190260480800f),(recBits% 11 0x3e0bc0f80a1141e83505530a594aa8c516a2944a8750ca14f21e33c064cc89902b055caa94928c514658ca1902b8568ac1542a4540a50d019c330650bc1702d85a0b21602b8550800fc1f03d06c0d41a0330640c41802f05c0881081f03806c0d0130240440800f),(recBits% 11 0x3e0fc1781f0142283505530a5d4aa9451ca354628b510a1d432853c8784f0194326644c81582ae558aa954292520a3945198328640ac1562a4538a614a1a0338650c81782e8590b01581f83e0780d81a8340620bc168220420800f81d03806c0d01902604808810),(recBits% 11 0x7c1f81f0142684507a0ca5d4b28d518a2d43a8650a790f11e1328648c89902b0558aa14928e518a28cc196324640ae1582ac548a814e298528680ce1902f05d0b816c2c8580ae1542003c06c0d41983005c0b4110210400740e01b03204c09010)]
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
def z6 : ℕ × Shade := ((recBits% 11 0xe03925246484628c101990ac242484504180284504a01122204148208911021428850094124220300560981281a02e0380680c), 7)
def d6 : Data := ⟨![[(1, 5), (3, 4), (5, 6), (7, 3), (8, 2)], [(1, 2), (4, 8), (6, 6), (7, 5), (8, 3)], [(0, 5), (2, 2), (4, 0), (5, 8), (8, 1)], [(3, 3), (4, 2), (5, 5), (6, 8), (8, 6)]], ![[[34], [34, 257]], [[18], [384], [18, 384]], [[5], [17], [33]], []]⟩
def k6 : Cache := ![(recBits% 11 0x3e0bc0f80a1141e82a9852aa514728c516a2543a8650a790f19e13c0650c9992322640ac1572ac554a494728c514660cb1902b8558a814c294340660ca1902f05d0b61642c0570ac1542003f07c0f01b0350680c41802d0440841001d03806c0d01902604808810),(recBits% 11 0x7c1780a1141e83505530a554a28e518a2d44a8750ca14f21e33c2780ca193320560aa954290518a28cc196328648c815a2b0558a915029c530670cc1902f05d0b21602b8550800fc1f03d0780d81a8340620c01702d0440841001f03a0700d81902604808810),(recBits% 11 0x7c1781f0142283d06530a5d4b29451aa3145a8a512a21431e23c2780ca193322640ac1572ac524a414728c330648c815c2b0558aa15229c340670c81782e85b0b41602b03f07c0f01b0340660c81883005e0b8110210400780e81b02604808810),(recBits% 11 0x1f05e07c0508a0f41a82a9752ca554a28e51aa3145a8a512a2143a8650a790f09e0328648c81582aa550a494728c330658c915c2b4558a9150294340670cc1742e05a0b21602b8550800fc1f03d06c0d01983005e0b81102104007c0f01d0360680c8130240440800f)]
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
def z7 : ℕ × Shade := ((recBits% 11 0xe00a1542248c908c518591321640b0d0520640a608a091020a410510a011422442052094124240460880c41301b02c0540a00d), 5)
def d7 : Data := ⟨![[(1, 1), (3, 8), (6, 0), (7, 3), (8, 2)], [(1, 3), (3, 1), (5, 0), (6, 8), (7, 2)], [(0, 8), (2, 6), (4, 3), (5, 7), (8, 4)], [(3, 3), (4, 0), (5, 2), (6, 6), (8, 8)]], ![[[10], [384], [10, 384]], [[10], [10, 80]], [[5], [20], [20, 33]], [[80]]]⟩
def k7 : Cache := ![(recBits% 11 0x7c1781a1141a82a9852aa514728c516a2543a8650a790f19e13c064cc89902b055caa94928c514660cb194320570ad1582ac548a814e298340670cc1943205e0ba1702d8590b015c2b05507e0f81e03606a0c41802f05a0881082003a0700d81a03204808810),(recBits% 11 0x1f07e0bc0509a1141a82a9752aa5146a8c516a2143a8650a790f09e0324644c81582ac550a494728c330658c815c2b4558a9150294340670cc1943205e0ba1702d8590b015c2b05507e0f81e03606a0c41802f05a0881001f03a0700d81a03204808810),(recBits% 11 0x3e0fc1781f0142283d06530a5d4b29451aa3145a8a512a21439e23c2780ca193322640ac1572ac550a494828c330650c91902b8560aa15229c530670c81782d85a0b21602b04007e0f81e03606a0d0198320600bc170220420800e81b02604808810),(recBits% 11 0xf83f05e07c0508a0f4154c29752ca514728d518a2d4528950ea19429e43c2780ca1902b0558aa95429251ca30cc196324570ab1542a4540a614a1a0338660c81782e85c0b41642c0570aa1001f83d06c0d41a0310600bc1702104007c0f01d03806c0d0190260480800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y17.B4


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y17.B8
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 280, 292, 322]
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

def z8 : ℕ × Shade := ((recBits% 11 0x380e84d0892518a30c6080ab0960a1141081902182302600a111222241c510a011221442050094120188300540a41201b02c0540a00e), 4)
def d8 : Data := ⟨![[(1, 7), (2, 0), (3, 8), (6, 1), (8, 5)], [(2, 5), (3, 2), (4, 8), (5, 0), (8, 6)], [(0, 6), (1, 0), (4, 3), (6, 2), (8, 1)], [(4, 2), (5, 1), (6, 5), (7, 3), (8, 0)]], ![[[6]], [[40], [40, 384]], [[17], [257], [18, 257]], []]⟩
def k8 : Cache := ![(recBits% 11 0x3e0fc0f80a1141e83505530a5d4b29451ca3145a8850ea19429e43c4784ca192322640ac1562a8524a3145196324640ae15a2b0558a915029c530a50d01983205d0b816c2c8580ae1542003f0780d81a8330620b8168220420740e01b02604808810),(recBits% 11 0xf83f03e0284507a0aa614ba9651ca354628b514a254428750c790f11e13c0650c999132055cab155292520a3145198328570ac1542a4538a614a1a0338650bc1742d8590ac1542003f07c0d41a0320620c01782d0440840f81d03806c0d0130240440800f),(recBits% 11 0x7c1f82f03e0283d06530a594aa9451aa3145289510a1d431e43c4784f0194322640ac1562aa524a394619832c650c91902b8560aa1522a0530670ca1902f05d0b41642c04007e0f41e03606a0d01802f05c0881082003c0740e01b03404c09011),(recBits% 11 0x3e0bc0f80a1141e8329852ca554728c514a25432853c878cf0194326644ac1572aa550a494828c514660cb1902b8568ac15229c528680ce1982f05d0b61602b8560800f81e83c06c0d41a0330640c41802f05a0881082003e0780e81c0360680c8130240440800f)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x1c07426494628c2c8990b2042282904205408600a094020c410508a011422443853090114190300560900c81802c0540a00e), 3)
def d9 : Data := ⟨![[(1, 0), (3, 2), (4, 5), (6, 6), (7, 4)], [(2, 1), (3, 4), (6, 8), (7, 6), (8, 7)], [(0, 6), (3, 0), (4, 7), (5, 5), (7, 1)], [(1, 7), (2, 6), (5, 2), (6, 4), (8, 1)]], ![[[130]], [[384], [9, 384], [12, 384]], [[9]], [[34], [96], [5, 96]]]⟩
def k9 : Cache := ![(recBits% 11 0x7c1f82f03e0284d08a0f4194ba96528a3545a8850ea19429e43c4784f0194322640ac1562aa524a314519832c650c815c2b0558a915029c530a50d019c328640bc1742d8590b01542003f0780d81a8340620c01782d0440841001f03a0700d81a03204808810),(recBits% 11 0x3e07c0508a0f41a82a9852ca554728c516a2944a8750ca14f21e33c2650c9991320560ab955292520a314519832c650c815c2b0558aa1522a0530a50d019c3285e0ba1702d8590b015c2b0550800fc1f03606a0c81883005e0881082003e0700d81a0260480880f),(recBits% 11 0x3e0fc1781f014268450752ea594aa94518a2d4528850ea18f11e13c0650c9991320560ab9562a8524a3946198328640ae1582ac548a714c1a0338650c81742d85a0b21602b04007c0f01b0350680c81802f0440841001f03c0740e01a02604808810),(recBits% 11 0x3e0fc1781f0142283d06a0aa614ba9451ca354628b512a2143a8650a784f0194324644c81582ac550a494728c514660cb192320570ad1522a0530a50d019c330640ba1702d8590b01582a84007e0f81e03606a0d01983005e0b8168220420800e81c03604c08810)]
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
def z10 : ℕ × Shade := ((recBits% 11 0xe00a1542648c9080cc8d612c158084908a0a410815021823005088810620a4105088a0a2120230440640a81482804c0940b80d), 4)
def d10 : Data := ⟨![[(1, 8), (4, 3), (5, 6), (7, 2), (8, 5)], [(2, 5), (3, 1), (6, 3), (7, 0), (8, 2)], [(0, 1), (1, 3), (3, 5), (6, 2), (8, 8)], [(2, 7), (3, 3), (4, 6), (5, 1), (6, 0)]], ![[[130]], [[68], [384], [96, 384]], [[3]], [[68], [9, 68]]]⟩
def k10 : Cache := ![(recBits% 11 0x3e0bc0f80a1141e83505530a554a28c516a2543a853c6784f0194326648c81582ae558aa954292520a394628a330648c815c2b4558a9150298528680cc1902f05d0b81602b8550800fc1f03d0780d81a8340660c41802e05a0881082003e0740e01b03404c08810),(recBits% 11 0xf82f0142283d06a0aa614b29551ca3145a8950ca14f21e33c2650c9991320560ab949290518a28cb194320570ad1582ac550a914e298528670cc1942f05d0b81682c8580ae1582003f07c0d81a8340640c41802f05a0881001f03a0700d81a0240440800f),(recBits% 11 0x7c1f82f0342283d06530a5d4b295528a3946a8a512a21439e43c2780ca192322640ac1562aa524a3946198324640ae15a2b0550a915029c530680cc1943205e0ba1702c8580ac1001f83d0780d81a8320620c0170220420800f01c03606809811),(recBits% 11 0xf84f05e07c0509a1141e83505530a5d4aa8e51aa3145a8a512a2143a853c4784f0193322640ab15529051ca30cc194320570ac1562a8538a614a1a0338650bc16c2d0590b01582a84007e0f81b0350680c41802d0420800f81d03806c0d0130240440800f)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x701600a152423146180b01190ac341482503205408608c0140224444838a21422804488810a144250490900c41802604806c0b00c), 6)
def d11 : Data := ⟨![[(2, 5), (3, 4), (4, 3), (6, 7), (8, 0)], [(1, 2), (5, 0), (6, 3), (7, 4), (8, 7)], [(4, 5), (5, 4), (6, 0), (7, 3), (8, 8)], [(1, 5), (2, 7), (3, 8), (4, 4), (7, 1)]], ![[[12]], [[34], [34, 129], [34, 384]], [[96], [384], [96, 257]], [[6], [18], [6, 80]]]⟩
def k11 : Cache := ![(recBits% 11 0x1f07e0bc0d08a0d4154ba9652aa3946a8c516a2944a8750ca14f21e23c2650c89902b0558aa94928e518a28cc194320570ad1562a8548a814e298528680ce1942f05b0b41602b0550800fc1a8340640c41802f0440841001f03a0700d8130240440800f),(recBits% 11 0xf82f03e0284506a0aa614b29451ca3145a8750ca14f21e33c0650c9991320560ab9552a8524a414628a32c650c815c2b4548a814e1a0338660ca1742e05b0b21602b8550800fc1e83c06c0d41a0310600bc1702d0440841001f03a06c0d01902604808810),(recBits% 11 0x3e0bc0d07a0d4154c295528a394628b514a2543a8650a790f1994326644ac1572aa550a414628a330658ca1902b8560aa1522a0538a50d019c330650bc1742e05b0b21602b04007c0f41e03606a0cc190310600bc1702104007c0f01d03806c0c8130240440800f),(recBits% 11 0x7c1f82f0342684507a0d4154ba96528a354628b510a1d429e43c6788f0992322640ac1572ac550a494828c514660cb1902b8568ac1562a4540a714c294340660c81782e0590ae1582a84007e0f01b0350660c41802e0440840e81b03204808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y17.B8


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y17.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [176, 200, 280, 292, 322]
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

def z12 : ℕ × Shade := ((recBits% 11 0x1c058070050aa13182033235848490820940c814c0941280448831052082845008a110210290510a01141882a0520a01302403005c0680c), 2)
def d12 : Data := ⟨![[(1, 4), (3, 0), (5, 7), (6, 1), (8, 8)], [(0, 0), (3, 4), (4, 6), (5, 8), (7, 1)], [(1, 8), (2, 6), (6, 0), (7, 3), (8, 5)], [(3, 6), (4, 8), (6, 5), (7, 0), (8, 3)]], ![[[10]], [[33], [129], [40, 129]], [[132], [18, 132]], [[80], [80, 129]]]⟩
def k12 : Cache := ![(recBits% 11 0x3e0fc0f80a1141e8329852ea594aa9451ca354628b512a2143a8650a790f09e0328648c89902b0558aa94928c514660cb1902b8568ab152298528680ce1943205e0ba1702c8580ae1582a84007e0f81e03606a0c41802f05a0881001f03806c0d01902604808810),(recBits% 11 0x7c1f82f03e0284d08a0ea5d4b295528a354628b514a21431e43c4784f0194326644c81582ae558aa14929051ca30cc194320570ac1562a8538a60d019c328640bc1742d8590b01582003f07c0f01b0350680c81883005e0841001f03c0740d81a02604808810),(recBits% 11 0x7c1781f0142283d06a0aa594a28e518a2d44a8750a790f19e13c0650c89902b055caa149290518a28cc194324640ad1582ac548a814e298528680ce1983205e0ba16c2c8580ae1582a84007e0f81e03606a0d01983005e0b8168220420800e81c03604c08810),(recBits% 11 0x7c1781f0142283d06a0aa614aa9451ca3145a8a512a1d431e43c6784f0193320560ab9552a8524a414628a32c650c915c2b4558aa1522a0538a614a1a0338660c81782e05a0b21602b8550800fc1f03d06c0d41a0330620c0170220420800f81e03a0700d8190240440800f)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x701600a1124a48c908c701990a1142082d03205306504a0112144228440850a21282484608a110190310540a41402402c0500680c), 2)
def d13 : Data := ⟨![[(0, 8), (4, 5), (5, 3), (7, 1), (8, 0)], [(1, 4), (2, 1), (5, 6), (6, 7), (8, 3)], [(2, 8), (3, 3), (4, 1), (7, 4), (8, 6)], [(3, 5), (4, 4), (5, 1), (6, 6), (7, 7)]], ![[[384], [3, 384], [96, 384]], [[68]], [[12], [132], [18, 132]], [[40], [40, 129]]]⟩
def k13 : Cache := ![(recBits% 11 0x1f05e0284507a0ca614aa9451ca3145a8950ea18f21e33c2650c99902b055cab1552a8520a394619832c648c815c2b4550a9150298340670cc1902f05d0b81682c8580ae1001f83e07a0f01b0350680cc1903105e0b81082003e0780e81c03604c09010),(recBits% 11 0x3e0fc1781f0142283d0652ea594a28e51aa3145a89510a19429e43c2780c9191320560ab14928e518a28cc196324570ad1562a4540a614a1a0338660c81782e85b0b215c2b0550800fc1e0360680cc1883005e0b4110210400740e01b03204808810),(recBits% 11 0xf82f03e0283d06a0aa614b28e518a2d43a8650a790f19e23c2650c99902b0558aa94929051ca3145198328640ae15a2b0558aa1522a0538a614a1a0338650ba16c2d0590b01582a83f07c0d81a8340640c41802d0440841001f03a0700d81a0260480880f),(recBits% 11 0xf83f05e0684d08a0f4154ba9652aa5146a8c516a2943a8650a790f09e0328648c81582ac550a494728c514660cb15c2b4558a9150298528680ce1983205e0b81682c0570aa1001f03d06a0d0198310600b81102104007c0f01d03806c0d0130240440800f)]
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
def z14 : ℕ × Shade := ((recBits% 11 0xe02c034224946380d016022c158084908a10412810c118028450489905208288508a011422443850094124240450620a81402604a0580a00e), 1)
def d14 : Data := ⟨![[(1, 8), (3, 4), (4, 5), (6, 2), (8, 0)], [(2, 6), (3, 3), (5, 0), (7, 4), (8, 2)], [(0, 0), (4, 4), (6, 7), (7, 8), (8, 3)], [(1, 3), (4, 0), (5, 2), (6, 4), (8, 5)]], ![[[10]], [[12], [384], [40, 384]], [[65], [257]], [[96], [6, 96], [18, 96]]]⟩
def k14 : Cache := ![(recBits% 11 0x3e0fc1781f0142283d06a0aa614ba9652aa514728c516a254428750ca14f21e13c0650c89902b0558aa94928e518a28cc196328640ae15a2b0558a915029c530680ce1943205e0ba16c2c8560aa1001f03c06c0d41883005e0b41082003e0740e01a03204c09011),(recBits% 11 0x3e0bc0d08a0f41a82a9852ca554628b514a2543a8650a790f19e13c0650c9992322560ab9562aa524a414728a330658c815c2b4558a9150298528680ce1983285e0ba1702d85a0b015c2b05507e0f81b0350680c81883005e0881081f03a0700d81a0260440800f),(recBits% 11 0x7c1781f014228329852aa514728c516a2944a8750c790f19e13c0650c99902b0554aa14828c330658c91902b8568ac1562a8548a714c1a0338660c81782e85a0b21602b84007e0f81e83c06c0d41a0330640c41802f05c0881082003e0740e01b03404c09011),(recBits% 11 0x1f07e0bc0f80a1141e83505530a5d4b295528a3946a8b512a2143a8650a784f0194324640ac1562aa550a494728c330658c91902b8568ab1522a0530a50d019c330640bc1742e0590b01542003f07a0f01a8340660c41802f05c0b4110210400700d81a03204c08810)]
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
def z15 : ℕ × Shade := ((recBits% 11 0xe03a1324a314618c101602322640b05602114148250420640a600a1906114224438520a2128240440620c0140250360580a814), 3)
def d15 : Data := ⟨![[(3, 4), (4, 2), (6, 7), (7, 0), (8, 1)], [(1, 4), (2, 5), (5, 2), (7, 1), (8, 0)], [(2, 1), (4, 0), (5, 5), (7, 4), (8, 6)], [(3, 8), (4, 4), (5, 7), (6, 6), (8, 5)]], ![[], [[132], [3, 132]], [[20]], [[80]]]⟩
def k15 : Cache := ![(recBits% 11 0x1f05e07c0508a0f41a82a9852ca514728b514a2543a8650a78cf09e032864cc81582aa550a494828c330650c915c2b4560ab1542a4540a714c294340670cc1902f05d0b81682c0570aa1001f83e07a0d41a0330620c0178220420800f81e03a0700d0190260440800f),(recBits% 11 0xf82f03e0284507a0d4154c29451ca3145a8950ea19429e43c2780ca193324644c81572ac550a494828e518658c91902b8568ab1522a0530a50d019c330640bc1742e0590ae1582a84007e0f81e0360680cc1883005c0b4110210400740e01b03204808810),(recBits% 11 0x7c1781f0142283d06a0aa614b29551ca3145a8a50ea19429e43c6784ca193324640ac1572ac524a394628a330658c815a2ac550a9150298528670cc1782e85a0b21602b84007e0f81e83606a0d0198310600bc1702d0440841001f03a0700d81a0260480880f),(recBits% 11 0x1f07e0bc0d08a0f41a82a9852ea594aa9451ca3545a8a512a1d432853c8784f0194324560ab1552a8524a394519832c648ae1562a8548a814c1a0330640ba1702d0590b015c2a84007e0f81e83606a0d0198310600bc170220420800f81d0380680c8130240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y17.B12
