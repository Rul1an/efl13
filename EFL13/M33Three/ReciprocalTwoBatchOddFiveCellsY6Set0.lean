module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [56, 196, 266, 336, 416]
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

def z0 : ℕ × Shade := ((recBits% 11 0x3a0740542a835021542880cc4920a22442881042073064808510920a2484888a1081402584608a0c4128240320600b014), 0)
def d0 : Data := ⟨![[(0, 7), (3, 8), (4, 5), (5, 2), (8, 6)], [(3, 4), (5, 7), (6, 5), (7, 6), (8, 2)], [(1, 7), (3, 6), (4, 3), (7, 5), (8, 8)], [(1, 2), (4, 4), (5, 5), (6, 3), (8, 1)]], ![[[17], [12, 17], [17, 96]], [[136], [65, 136]], [[18], [136], [18, 136]], [[34], [34, 72]]]⟩
def k0 : Cache := ![(recBits% 11 0x1a2f45a8ad14a1141e832d45a2b41562ab554a3946a8c516a2944a8850e790f11e02d85acb516829a530a594a29251ca30b616a2d0570ac1562a8548a714c1a0338650c81782e85a0b01582003e0780c41802f0440841001f03c0740e01a02604808810),(recBits% 11 0xd17a2d4568a508a0f419692d15a0ab15528e518a2d4528950ea19429e43c6780b616b2d2538a594a290518a28b816c2d0570ad1582a4540a714a1a0338660ca1902f05d0b816c2d0590ae1582a83f07c0f41883005e0b81102104007c0f01d0380680c8130240440800f),(recBits% 11 0x345e8b515a2942283d06a0ab5168ad0558aa94728c516a1d432853c6788f09e02d85acb516829c534a614929051ca31451702dc5b0b415c2b4560ab1522a0538a614a1a0338650c81742d8590b01542003f07c0f01883005a0881081f03a06c0d01902604808810),(recBits% 11 0xd17a2d4568a508a0f4156a2d35a4ab155aaa552aa146a8c516a254428750ca14f21e13c05a8b496829c530a594928e5185c0b716a2d0570ad150298528670cc1902f05d0b81642c0570aa1001f83e07a0c41782e05a0881001f03a0700d01902604808810)]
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
def z1 : ℕ × Shade := ((recBits% 11 0xe81d015061542882101a02b1248088910a0640a810c0123212420710e11c02484808b10a128248470620980d0190300540a00c), 1)
def d1 : Data := ⟨![[(3, 3), (4, 4), (6, 6), (7, 5), (8, 7)], [(2, 6), (3, 0), (5, 4), (6, 5), (8, 8)], [(1, 2), (2, 8), (4, 5), (5, 6), (8, 4)], [(1, 4), (4, 3), (6, 7), (7, 8), (8, 0)]], ![[[136]], [[36], [72], [36, 72]], [[18], [34], [36]], [[66], [130]]]⟩
def k1 : Cache := ![(recBits% 11 0x68bd16a2b45284506a0ab51692d0558aa54728c516a2943a8650a790f19e13c05b0b596929c534a5949290518a28b816c2d45a0ae15a2b0558aa1522a0538a614a1a0338660c81782e85a0b21602b8550800fc1f03d0620c01782104007c0f01d03806c0d0130240440800f),(recBits% 11 0x68bd16a2b42283d065a8b4d692d15a0ab155aaa51ca354628a512a2143a8650a790f09e02d45a0a714c296528a494728a2e05a8ad1562a8548a814c294340670cc1782e85c0b61602b8560aa1001f83e0620c0168220420800f81d03806c0d0130240440800f),(recBits% 11 0xd17a2d45283d06a0ab5169ad15a0ab1552a9550a3946a8c516a254428750ca14f21e23c2780b616b2d45a0a714d29852ca494828e518a28b81682b8560a914e298340670c81782d8590b01542003f07c0c01782e05a0881082003a0700d81902604808810),(recBits% 11 0x68bd16a2b45284507a0d4156a2d25a0ab1552a9550a3145a8950ca14f21e33c2780b61692d0538a694828c5145c0b716c2d45a0ae1582ac548a814e298528670cc1902f05d0b81642b8550800fc1f03d0780c41802f05c0881081f03a0700d81902604808810)]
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
def z2 : ℕ × Shade := ((recBits% 11 0x741d41a810a60941080d016023104828890520941081502182302600851071c43844508810c148258320620c0130240340640a80c), 4)
def d2 : Data := ⟨![[(0, 6), (2, 3), (3, 1), (4, 7), (6, 5)], [(3, 3), (4, 5), (5, 2), (7, 6), (8, 0)], [(1, 0), (2, 8), (6, 6), (7, 5), (8, 1)], [(1, 3), (4, 1), (6, 2), (7, 0), (8, 6)]], ![[[9], [12], [12, 65]], [[144], [72, 144]], [[6], [260], [72, 260]], [[144], [6, 144]]]⟩
def k2 : Cache := ![(recBits% 11 0xd17a2d45284d07a0cb51692d15a0ab155aa9550a394628b514a25442873c4784f016b2d25a0a694c296528a414728c2e05b8b61682b4560ab1542a4540a714c1a0330640bc1702d85a0b215c2b0400780c0170220420800e81c03604c09010),(recBits% 11 0xd17a2d45284507a0d4156a2d0558aa954a8e518a2d4528950ea18f21e33c2780b596a2d2538a694c296528a494828e518a28b716a2d0570ad1542a4540a614a1a0338660c81782e85c0b41602b8550800fc1f03d0620c01782204007c0f01d0380680c8130240440800f),(recBits% 11 0xd16a2942283d06a0ab51692d15a0ab1552a9550a394628b512a1d432853c878cf09e02d85acb494e29a52ca494828a2e05b8b615c2b0558a915029c530a50d019c330640bc1742e0590b015c2b04007e0f81e03105e0b8168220420740e01b03204808810),(recBits% 11 0xd17a2d4568a508a0f41a82ad45a0ab1552a9550a394628b512a1d431e43c6784f016c2d25a0a714d296524a414628a2e05b0b51682b8568ac1562a4540a714c294340670cc1902f05d0b81642b8550800fc1f03d0780c41802f05c0b41082003e0740e01a03204c09011)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x74054182504608405808c498822141482503123212420820e21262284408610a21029051094124240460880c41802604a0600a80f), 0)
def d3 : Data := ⟨![[(3, 5), (4, 8), (5, 6), (7, 3), (8, 4)], [(1, 2), (2, 4), (6, 6), (7, 8), (8, 5)], [(3, 7), (4, 3), (5, 2), (6, 4), (8, 6)], [(1, 4), (4, 1), (5, 3), (7, 7), (8, 8)]], ![[], [[130], [130, 260]], [], [[18], [18, 36], [18, 257]]]⟩
def k3 : Cache := ![(recBits% 11 0x345e8b515a2941e835055a8b49682ac554aa54728b514a1d432853c878cf09e02d85acb514e29852ca514929051ca31451702dc5a0ae15a2ac548a814c294340670c81782e85c0b41642c0570800f81e8310600b81102104007c0f01d03806c0d0190260480880f),(recBits% 11 0x1a2f45a8a508a0f41a82ad45a4b45682ac554aa54728b512a1d429e43c6784f016c2d25a0a714d296524a414628a2e05b0b415a2b0558a915029c530a50d019c3205e0ba1702d8580ae1582a84007e0f81e0310600b8168220420800e81c03604c08810),(recBits% 11 0x345e8b515a1141e82ad45a6b49682ac556aa546a8c516a2944a8750ca14f21e13c05b0b516929c530a514928e518a28b816e2d45a0ae15a2ac550a9150298338660c81782e85c0b21602b8550800fc1f03005e0b81102104007c0f01d0380680c8130240440800f),(recBits% 11 0xd16a2b45284506a0ab51692d0558aa954aa851ca3145a8950ea18f21e33c2780b596a2d25a0a714d296524a414728a2dc5a8b415c2b4558a914c294340670cc1902f05c0b21602b8550800fc1e83c0620c01782e05a0881082003a0700d81a03204808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B0


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [56, 196, 266, 336, 416]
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

def z4 : ℕ × Shade := ((recBits% 11 0xd42a830ae0941080ac45882424448850520840c81502182242420838e21c23804808910c2102984404a0900d0190300580700d), 6)
def d4 : Data := ⟨![[(0, 0), (2, 2), (4, 3), (6, 5), (7, 1)], [(3, 1), (4, 2), (5, 8), (6, 0), (8, 3)], [(1, 3), (3, 5), (6, 7), (7, 2), (8, 1)], [(1, 4), (4, 5), (5, 3), (7, 8), (8, 7)]], ![[[17], [17, 72], [17, 260]], [[72]], [[66], [72], [130]], [[130], [144]]]⟩
def k4 : Cache := ![(recBits% 11 0x34628b514a1342283ad35a2b4155aaa552aa14628b514a2143a863c8788f09e02d85a8b414c296528a494728c2dc5b0b415c2b4560aa15229c530680ce1902f05d0b61602b04007e0f81883005c0881082003c0740e01b02604808810),(recBits% 11 0x1a2f45a8ad14a1141e82ad45a6b49682ac556aa954a8e51aa3145a8a512a2143a8650a790f09e02d85a8a714c296524a31451702dc5a8ae15a2a8548a814c294340670c81782e05a0b21602b84007c0f41802f05c0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0xd17a2d45283d06a0ab51692d15a0ab1552a851ca3144a8650a790f19e13c05b0b414d296524a414628a2dc5b0b51682b8560ab1522a0538a50d019c330650c81782e85c0b61602b8560aa1001f83e0780c41802f0440840f81d03806c0d01902604808810),(recBits% 11 0x68bd16a2942283d06a0ab51692ac554aa55428e518a1d432853c878cf096c2d65a8b496829c534a614b29251ca31451702dc5a8b415c2b4558a9150294340660c81782e85c0b21602b8550800fc1f03d0780c41802e05a0841001f03a0700d81a02604808810)]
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
def z5 : ℕ × Shade := ((recBits% 11 0x1d05a06a0d408550a61441280ac498824144681902a04302428849041c42404508810a210240470620c0130240360580a80e), 0)
def d5 : Data := ⟨![[(1, 2), (3, 6), (5, 7), (7, 1), (8, 5)], [(1, 3), (3, 2), (4, 7), (5, 8), (6, 4)], [(2, 7), (4, 6), (6, 8), (7, 3), (8, 1)], [(2, 2), (3, 1), (4, 5), (6, 7), (7, 4)]], ![[[34], [34, 136]], [[96], [18, 96]], [], [[144], [65, 144]]]⟩
def k5 : Cache := ![(recBits% 11 0x68bd16a2b45284507a0cb51692d1558aa95428e518a2d44a8650a790f19e12d85acb516829c534a614928e518a28b816a2d0568ab1522a0530a50d019c330650c81782e05b0b21602b8560aa1001f83e0780c01782d0440841001f03a0700d81902604808810),(recBits% 11 0x1a2f45a8ad14a1342283d055a8b4d682ac554aa14728d518a2d44a8850ca14f11e02d65a8b414d29852ca414728c5145c0b616a2d0570ac1562a4538a60d019c328640bc1742d8590ac1542003f07c0c41802f05a0881001f03a0700d81a03204808810),(recBits% 11 0x68bd16a2b42283d06a0ab51692d0558aa55428e518a2d4528950ea18f21e33c2780b616b2d25a0a714d294520a314516e2d85a8ae15a2b0558aa15229c530a50d019c3305d0b81682c8580aa1001f03d0620c01782e05a0881081f03a0700d8130240440800f),(recBits% 11 0x1a2f45a8ad09a1141e832d35a2aad552a851aa3145a8a50ea19429e43c4784b616a2d0538a614b294524a39451702dc5b0ae15a2ac550a915029c530a50d019c3285e0ba1682c8580ac1542003f07c0c41802d0440841001f03a0700d81a0240440800f)]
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
def z6 : ℕ × Shade := ((recBits% 11 0xe80a85506a042b82504602a434448851020a40c814c1181240424841071c438048890112218290450880c40c01602a0500700c), 1)
def d6 : Data := ⟨![[(1, 6), (2, 5), (3, 4), (5, 0), (7, 3)], [(2, 8), (5, 7), (6, 2), (7, 5), (8, 3)], [(4, 6), (5, 8), (6, 4), (7, 2), (8, 0)], [(1, 7), (3, 6), (4, 2), (6, 5), (8, 4)]], ![[[36], [130], [36, 130]], [[36]], [[96], [144], [96, 257]], []]⟩
def k6 : Cache := ![(recBits% 11 0xd18a2f45a84d08a0f41a82ad35a4b45682ab552aa146a8b510a1d431e43c4784b616b2d25a0a694c296524a414728c5145b0b415c2b0558a914c294340670c81782e05b0b015c2b0550800fc1e03105c0b4110210400740e01b03204c09011),(recBits% 11 0x68bd16a2b422835055a8b4968aac554aa14728c516a2944a8750ca14f21e33c05b0b59692d0534a594a292520a30b716c2b8568aa1522a0538a50d019c330650bc1742e05b0b41602b8560aa1001f83d0620c01782e05a0881082003e0740e01b0260440800f),(recBits% 11 0x68bd16a2b41e835055a8b49562aa552aa14728b514a2543a863c878cb616b2d25a0a714d296528a494828a2e05b8b61682b8560aa1522a0528680ce1942e85c0b61642c0570ac1001f03d0780c01782e05a0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0xd17a2d45284506a0ab5169ad15a0ab155aaa51aa3145a89510a1d429e43c4780b616a2d0538a614b29251ca31451702dc5b0b51682b8568ab15029c530a50ce1943205e0ba16c2c8580ac1542003f0780c41802f05a0881082003e0740e01b03404c08810)]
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
def z7 : ℕ × Shade := ((recBits% 11 0xe80a8550614c1380d0118931048290111a0a40a6049010a212420829041c43847009210c214258460640c40c81802c0540a00c), 1)
def d7 : Data := ⟨![[(2, 2), (3, 4), (5, 5), (7, 0), (8, 3)], [(0, 8), (4, 5), (5, 3), (6, 0), (7, 7)], [(1, 5), (3, 3), (6, 8), (7, 6), (8, 0)], [(3, 5), (4, 2), (5, 8), (6, 4), (8, 7)]], ![[[36], [36, 144]], [[65], [144], [9, 144]], [[136], [34, 136], [136, 257]], [[96], [96, 257]]]⟩
def k7 : Cache := ![(recBits% 11 0xd17a2d45684506a0ab4968ad0558aa95428e518a2944a8750c790f19e12d85acb516829c534a614b294520a394628a2e05b8ae1562a8548a814c294340660ca1782e85c0b61682c8580ae1542003f07c0c41782d0420800f81d03806c0d0130240440800f),(recBits% 11 0xd18a2f45a8ad09a1141d69ad0556aa954a8d518a2d4528850ea18f21e13c05b0b51692d0530a594a2925185c0b716a2d0570ab1542a4540a60d01983205e0ba1702c8580ae1001f83e07a0f01882f05c0881081f03c0700d81a02604808810),(recBits% 11 0xd17a2b45284507a0cb51692d0558aa14728c516a2543a8650a790f19e13c05b0b596829c534a59492905145c0b716c2d45a0ad1582ac548a714c294338660ca1902f05d0b61642c0570ac1542003e0780c01782d0440841001d03806c0d01902604808810),(recBits% 11 0x1a2f4568a508a0f4196a2d35a4b41562ab552a394628b514a254428750a790f016c2d45a4a614b294524a394628a2e05a8b415c2b4558aa1522a0530a50d019c330640bc1742d0590ae1542003f07c0f41883005e0b81102104007c0f01c0360680c8130240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B4


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B8
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [56, 196, 266, 336, 416]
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

def z8 : ℕ × Shade := ((recBits% 11 0xe82d0150a154298230420340580890920a2244288105205408608c0980240424841071c22484888b108140250480660981201a0320600b00d), 7)
def d8 : Data := ⟨![[(1, 0), (2, 5), (5, 4), (6, 2), (7, 8)], [(2, 2), (5, 0), (6, 6), (7, 1), (8, 8)], [(1, 1), (3, 3), (4, 8), (7, 2), (8, 0)], [(0, 6), (3, 0), (5, 3), (6, 5), (8, 2)]], ![[[34], [130]], [[36]], [], [[9], [9, 260]]]⟩
def k8 : Cache := ![(recBits% 11 0x1a3145e8b514a1342283d06a0ab4d692d15a0aad552a9550a3545a8850ea19429e43c2780b616a2d25a0a714c29651ca31451702dc5a0ad1562a4540a614a1a0338660c81782e85c0b21602b85607e0f81e0310600bc168220420800e81c03204c08810),(recBits% 11 0x345e8b515a1141e835055a8b45682ac554aa55428e518a2d4528950ea19429e43c6780b61692d0538a694b294520a31451702dc568ac1542a4538a50d01983285e0ba1702d85a0b21602b85507e0f81e8310600bc1702d0440841001f03a0700d81a02604808810),(recBits% 11 0x68bd16a2942283d06a0ab5168ad0558aa95428e518a2d44a8750a790f19e23c2780b616b2d4538a694c292520a31451702dc5b0b51682b8568ab1522a0538a60d019c3285e0ba16c2c0560aa1001f83c0620c01782d0440841001f03a0700d81a03204c08810),(recBits% 11 0x68bd15a2942283d065a8b4d692d1558aad552a851ca354628b514a25442863c8784f016c2d45a0a714b294524a39461702dc5a8ae15a2ac550a9150298340670cc1943205e0b816c2d0590b015c2003f07c0f01882f0440841001f03c0740e01b03404808810)]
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
def z9 : ℕ × Shade := ((recBits% 11 0x1d0350aa0c2a8530a209b116209092020a40e608c0980244480841061c622844886108140230450880c81201a0300540680c), 0)
def d9 : Data := ⟨![[(4, 3), (5, 4), (6, 2), (7, 6), (8, 1)], [(1, 2), (2, 6), (3, 3), (6, 8), (7, 1)], [(1, 8), (3, 6), (4, 4), (5, 1), (8, 3)], [(0, 6), (4, 2), (5, 3), (7, 7), (8, 4)]], ![[], [[66], [12, 66]], [[34]], [[17]]]⟩
def k9 : Cache := ![(recBits% 11 0x68bd16a2b45284507a0d4156a2d25a2ab1552a9550a394628a512a1d432853c878cf016c2d65a4b414d296528a494828a2e05b8b61682b8560aa1522a0538a50ce1983285e0ba1702d8590b015c2b04007e0f81e03005e0b8168220420800f81e03a0700d01902604808810),(recBits% 11 0xd18a2d45284d08a0f41a82ad35a4b45682ab552aa146a8c516a1d432853c8788f09e02d85a4b414c296524a394628a2e05b8b61682b8568ac1522a0538a614a19c330640bc1742e05b0b21602b8560aa1001f83c0600b8168220420800e81c03604c09010),(recBits% 11 0x345e8b515a1141e835055a8b4d68ad0558aad552a851ca3545a89510a1d431e43c4784f016c2d65a8b414e29852ca494828c5145c0b616a2d0570ac15229c530a50d01943205e0ba16c2c8580ac1542003f0780c41782d0440841001f03a0700d81a03204808810),(recBits% 11 0x345e8b515a2942283d065a8b49682ac554aa55428c516a2944a8750c790f09e02d85acb51692d0538a694c296528a414728c2e05b8b51682b8568ab1522a0530680ce1983205e0ba1702d0590ae0fc1f03d0780c41802f05c0881082003e0780e81c03604c09010)]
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
def z10 : ℕ × Shade := ((recBits% 11 0x3a0ea0c298510418924248088910a05408608c09222404288490820e24848890114220420520a2120230450880c41301b02c0500700d), 5)
def d10 : Data := ⟨![[(3, 7), (4, 4), (5, 2), (7, 1), (8, 6)], [(0, 2), (1, 4), (4, 8), (6, 3), (8, 7)], [(3, 1), (5, 3), (6, 0), (7, 2), (8, 4)], [(1, 2), (4, 3), (5, 4), (6, 1), (7, 7)]], ![[[136]], [[17], [65], [66]], [], [[18], [66], [18, 36]]]⟩
def k10 : Cache := ![(recBits% 11 0x345a8ad14a1141e835055a8b49682aa552a394628b514a2543a8650a78cf09e02d85acb516929c534a614b292520a394628a2e05b8b515c2b4558aa152298528670cc1902f05c0b41642c0570800fc1e8310600bc1102104007c0f01d03806c0d0190240440800f),(recBits% 11 0xd17a2d4568a508a0f4196a2d35a2b41562ab554aa55428e51aa314528950ea18f21e23c2780b616a2d25a0a614a2925185b8b616a2d0570ad1582a8548a814e298340670ca1902f05d0b41602b04007e0f81e8310600bc1102103c0740e01b03404c09011),(recBits% 11 0x345e8b515a1141a82ad45a4b45682ac554aa54728b514a2543a853c878cf016c2d65a4a714d296528a494828c5145c0b716c2d0570ad1582a8548a814e1a0338660ca1902f05d0b816c2c8580ae1582a84007c0f41802f05c0881082003e0780e81c0360680c8130240440800f),(recBits% 11 0x68c516a2b45284d08a0f41a82ad35a4b4155aaa552aa146a8c516a2143a853c8784f016c2d45a4b414c296524a394628a2dc5a8b415c2b4558a914c294340670cc1902f05c0b015c2a84007e0f81e8310600b8168220420800f81d03806c0d01902604808810)]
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
def z11 : ℕ × Shade := ((recBits% 11 0x1d03a02a1541a810a209c0662490511221414820c012224042c8290412424445089110218420520a012824847062098128240320600a00d), 5)
def d11 : Data := ⟨![[(0, 6), (3, 3), (4, 1), (6, 2), (8, 0)], [(1, 0), (4, 4), (5, 8), (7, 7), (8, 6)], [(1, 4), (2, 7), (6, 0), (7, 1), (8, 2)], [(2, 0), (3, 8), (4, 3), (5, 4), (6, 6)]], ![[[65]], [[18], [34], [34, 257]], [], [[36], [17, 36]]]⟩
def k11 : Cache := ![(recBits% 11 0x1a2f45a8ad14a1141e832d45a2b41562ab554a3946a8c516a294428750c790f09e02d85a8b414e29852ca514928e2e05b8b616a2b8568ac1562a8548a814e298340670ca1902f05d0b61642c0560800f81e0310600bc110210400780e81c03404c08810),(recBits% 11 0x345e8ad14a1141e82ad45a4b41552a9550a394628b512a1d431e43c6784f016c2d65a8b496829c534a594929051ca314516e2d45a0ae1562a4540a614a1a0338660c81742e0590b01542003f07c0f41e03105e0b8168220420800f81d03806c0d01902604808810),(recBits% 11 0x68bd16a2942283d065a4b45682ac554aa55428e518a2d44a8650a790f09e02d85acb496829c534a5949290518a28b816e2d85a0ae15a2b0548a814e298528680ce1983205e0ba1702d8590b015c2b05507e0f81e0310600bc168220420800e81b03204808810),(recBits% 11 0xd18a2f45a84d07a0d4156a2d35a2b4155aaa550a3946a8c516a2944a8850ea18f11e13c05acb516829a530a514828c5145b0b515c2b0558aa15229c530a50d019c3285d0b61682c8580aa1001f83e0620c01782d0440840f81d03806c0d0130240440800f)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B8


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y6.B12
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [56, 196, 266, 336, 416]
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

def z12 : ℕ × Shade := ((recBits% 11 0xe82d03a0214c2882101a023126229092022140e604c0122242480859061c622842851090118228440640900d01802a0500700d), 0)
def d12 : Data := ⟨![[(2, 8), (5, 5), (6, 2), (7, 1), (8, 4)], [(1, 2), (5, 1), (6, 5), (7, 3), (8, 6)], [(1, 7), (4, 6), (6, 1), (7, 4), (8, 2)], [(2, 7), (3, 5), (4, 3), (5, 6), (8, 8)]], ![[[260], [33, 260], [96, 260]], [[96], [3, 96]], [[18], [18, 136]], []]⟩
def k12 : Cache := ![(recBits% 11 0x345a8ad08a0f4156a2d25a0ab154aa851ca3145a8a512a1d431e43c6780b616b2d25a0a714d296520a31451702dc5b0ad1582a8548a814a1a0338650bc1702d85a0b21602b8560aa0fc1f03d0620bc1702d0440841001d03806c0d0130240440800f),(recBits% 11 0xd17a2d45284506a0ab5168ad0558aa954a8e518a2d44a8750ca14f21e02d85acb496829c534a5949290518a28b816e2d85a0ae15a2b0548a814e1a0338660ca1782e85c0b21602b8560aa1001f83e07a0f01883005e0b41102103e0740d81a03204808810),(recBits% 11 0xd17a2b45284507a0d4156a2d25a0aa954aa851ca3145a8950ea19429e43c6784f016c2d65a4a714d296524a31451702dc5b0b51682b8560ab15029c530a50ce1983205e0ba1642c0570800f81e83c0620c01702d0440841001f03a0700d81a03204c09011),(recBits% 11 0x345e8b515a1141e82ad45a6b41562ab554aa14728d518a2d4528850ea19429e43c2780b616b2d4534a614b294524a414728c5145c0b616a2b8560ab1542a4538a614a1a0338650bc1742d85a0b21602b04007e0f81883005e0b4110210400740e01a0260440800f)]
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
def z13 : ℕ × Shade := ((recBits% 11 0x741681d010ae08c05808c4588242480889039802444849010a20c41470893112220430840a0128248460640c40d01802c0540a00c), 0)
def d13 : Data := ⟨![[(3, 5), (4, 7), (5, 4), (6, 2), (8, 6)], [(0, 2), (3, 3), (6, 5), (7, 6), (8, 1)], [(1, 7), (2, 4), (3, 1), (4, 8), (8, 5)], [(1, 2), (4, 3), (5, 6), (6, 8), (8, 4)]], ![[[72]], [[65], [257], [144, 257]], [[6], [20]], [[18], [34], [66]]]⟩
def k13 : Cache := ![(recBits% 11 0x345a8ad14a1141e835055a8b4d692ac556aa54728d518a2d45289510a1d432853c8784f016c2d4538a594a28e518a28b816e2d45a0ae15a2ac550a9150298340670cc1902e85c0b41642c05507e0f81e8310600bc170220420800f81d03806c0c8130240440800f),(recBits% 11 0x345e8b515a1141d6a2d15a0ab1552a851ca3145a8a512a1d431e33c2780b616b2d0538a694b294524a30b816e2d85a8b415c2b4560aa1522a0530670cc1943205e0b816c2d0590b015c2b04007c0f01883005e0881081f03c0740e01b03404808810),(recBits% 11 0x68bd16a2942283d06a0ab4968ad0558aad5428e51aa3145a8950ea19429e43c6784f016c2d65a4a714d298524a414728c5145c0b61682b8568ac1562a0538a614a1a03205e0b816c2c8570aa1001f83c0620c01702d0420800e81c03604c09010),(recBits% 11 0x68bd16a2b42283d055a8b4d692d0556aa954aa851ca354628b512a1d432853c8784f016c2d45a4b414c296524a31451702d45a0ae15a2a4540a614a1a0338660c81782e8580ae1542003f07a0f01883005e0b8168220420800f81d03806c0d01902604808810)]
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
def z14 : ℕ × Shade := ((recBits% 11 0x1d05a06a154085704202b12622c4120a40440829039832124187088a112220420520900c41802604a0900d01902c0500680c), 1)
def d14 : Data := ⟨![[(0, 6), (3, 5), (5, 4), (6, 3), (8, 0)], [(2, 8), (3, 6), (4, 7), (7, 5), (8, 3)], [(1, 0), (4, 6), (5, 3), (7, 2), (8, 7)], [(1, 5), (3, 4), (4, 8), (6, 6), (7, 0)]], ![[[65], [72]], [[12], [144], [6, 144]], [[34], [144], [34, 144]], [[72], [130], [96, 130]]]⟩
def k14 : Cache := ![(recBits% 11 0x1a2f45a8ad14a1141e832d45a4b45682ac556aa95428e51aa2d45289510a1d431e43c2780b516829c530a594a2925185b8b51682b8568ab1542a4540a60d019c328640bc1742e05b0b41602b8560800f81e0310600bc1102104007c0e81c03604c08810),(recBits% 11 0x1a2f45a8ad08a0f41a82ad15a0ab1552a851ca3145a8a512a1d431e43c6788f096c2d65a8b414e29a530a594a292520a394628a2e05b8b616a2b8568ab1542a4540a714c294340670ca1782e85b0b41642c0560aa0fc1f0310600b4110210400740d81a0240440800f),(recBits% 11 0x68bd16a2b45283d06a0ab51682ac554aa55428e518a2d44a8750ca14f21e33c2780b616b2d45a4a714c296524a414728c5145c0b716a2b4558a9150298528680ce1983205e0ba1702c8580ae1001f83d0780c01782e05a0881082003a0700d81a03204c09010),(recBits% 11 0xd18a2f45a8ad14a1342283d06a0ab4d68ad0556aa95428d518a21432853c8784f016a2d0538a614b29251ca28b716c2d45a0ae15a2b0558a915029c530a50d019c3205e0ba16c2c0560aa1001f83e0780c41802f05a0881001f03a0700d81a02604808810)]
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
def z15 : ℕ × Shade := ((recBits% 11 0xe81d0150a14c1380d0118931148490520223414810c090820a410700921202284488610a2102504808e0c4180260340640c015), 7)
def d15 : Data := ⟨![[(1, 3), (3, 5), (4, 6), (6, 8), (8, 1)], [(2, 4), (4, 2), (5, 0), (7, 5), (8, 6)], [(0, 6), (4, 3), (5, 4), (6, 5), (7, 0)], [(1, 8), (2, 1), (3, 6), (7, 2), (8, 0)]], ![[[18], [66], [18, 260]], [[20], [36], [20, 257]], [[65], [65, 130]], [[136], [260], [20, 136]]]⟩
def k15 : Cache := ![(recBits% 11 0x68b515a2942283d055a8b4d68ad0558aa95428e51aa3145a8850ea19429e43c4784f016c2d45a0a614b29251ca30b816e2d85a0ae15a2ac548a814e298528680ce1943205e0ba1642b0550800fc1f0310600bc168220420800f81d03806c0d01902604808810),(recBits% 11 0x68bd16a2b41e835055a8b49682ac554aa55428e518a2d44a8750ca14f21e33c05b0b59692d0538a694c296528a494828e518a28b816a2b4558aa1522a0530a50d019c2f05c0b41642c0570aa1001f83e07a0c41802f05c0881082003e0740e01b0260480800f),(recBits% 11 0x68c517a2d4568a509a0f41969ad25a0aad552a9550a3545a8a510a1d431e43c2780b51692d0538a614b294524a38b816a2d0570ad1562a4540a60ce1983205e0b81682c8580ae1001f83e0780c41802e0440841001f03c0740e01b03404808810),(recBits% 11 0x1a2f45a84507a0d4156a2d25a2b41562a951ca3145a8950ea14f21e23c2780b59692d0538a694c292520a394628a2e05b8b61682b8568ab1522a0538a614a19c330640bc1742e05b0b21602b8560800fc1e0310600b8168220420800e81b03204808810)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y6.B12
