module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y9.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [100, 152, 259, 336, 416]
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

def z0 : ℕ × Shade := ((recBits% 11 0x3a0b40e80a8308a1041182103a06b026028490420540864c91121240428820c21822884508810a1482804b08c114220300520a013819), 5)
def d0 : Data := ⟨![[(1, 0), (2, 7), (3, 2), (5, 1), (8, 8)], [(0, 4), (1, 7), (4, 3), (5, 0), (8, 1)], [(4, 1), (5, 3), (6, 0), (7, 2), (8, 4)], [(3, 6), (4, 4), (6, 3), (7, 8), (8, 0)]], ![[[6], [12], [12, 18]], [[17]], [], [[192]]]⟩
def k0 : Cache := ![(recBits% 11 0x34ae94d28a2f45a8a3c4786f09e0bc0530a5d4b29451ca3145a89510a1d432852d85acb414e29a530a594928e518a28f41e43c4780cc192320570ac1562a4530a50d019c330640ba1702d8590b015c2a8400780d81a8330600b8168220420740e01b),(recBits% 11 0x34ae95529a5145e8ad14788f0de13c1780a614ba9652aa354628a512a214316c2d65a8b414e29a530a414728c3d0788f0198328648ae1582a8548a714c1a0338650c81782e85a0b21601f83e07a0f01b0350640c41802f05c0881082003c0740d81a),(recBits% 11 0x34ae95529a5145e8b514788f05e029652aa514728c516a2543a852d85acb496829a52ca51492905187a0f31e432c650c815c2b4560aa15229c528680ce1983285e0ba1702d8590b015c2b04007e0f81e83606a0d0190310600bc1702d0440800f81e03a0700d019),(recBits% 11 0x695d2aa5345e8ad14788f054c296528a394628b514a25432852d85acb494e29a528a494828c5147a0f31e4330658ca15c2b4560ab1542a4540a714c294340670cc1902f05c0b41642c0570aa1001f83e07a0d81a8330620bc170220420800f81e03806c0d019)]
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
def z1 : ℕ × Shade := ((recBits% 11 0x3a0b40d4184308209c0c604c058026242082904205244480859052083005088a10c214420520a0118228320620c01502904e0640c016), 6)
def d1 : Data := ⟨![[(0, 0), (1, 2), (4, 3), (5, 8), (8, 5)], [(3, 0), (4, 7), (5, 3), (7, 8), (8, 4)], [(0, 5), (4, 8), (6, 4), (7, 0), (8, 7)], [(2, 2), (5, 5), (6, 1), (7, 3), (8, 0)]], ![[[18], [18, 260]], [[264], [192, 264]], [[192], [9, 192], [20, 192]], [[132]]]⟩
def k1 : Cache := ![(recBits% 11 0x34ae94d28a2d4568a3c4786f09e0bc0530a5d4b295528a354628a512a214396b2d45a4b414e298528a494828c3d0788f0198328640ae1582a8548a714c19c328640bc1742c8580ac1001f83e07a0f01b0350680c81882f05c0881081e03a0700d81a),(recBits% 11 0xd2ba5345a8ad14788f09e029852ca554a28e518a2d4528950ea194296c2d65a8b494e29852ca5149290518a28f41e63c0660cb1922b4558aa1522a0528680ce1983205e0ba1702c8580ae1542003f07c0d81a8340660c41782e0440840f81e03806c0d019),(recBits% 11 0xd2ba554a694517a2d451e0bc0530a594aa9451ca3145a8950ea18b616b2d2538a694a292520a30f41e63c8780cc196328648c815c2b4558aa15029c530680ce1982f05c0b41642c05707e0f81e83c06c0d41a0330640c41802f0440841001f03c0740e01a),(recBits% 11 0x695529a5145e8b515788f05e029852aa394628a512a1d4316c2d65a0a714d296528a494628a3d0798f019832c650ae15a2b0550a915029c528680ce1982e85c0b61682c8580ae1582a84007e0f81e83606a0d0198320620c01782e05a0881001f03a0700d81a)]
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
def z2 : ℕ × Shade := ((recBits% 11 0xe81a8708a1041282303a06c0c604c053121242284105a04320484830c11802885088a1101442504908c1101482804e0680a814), 2)
def d2 : Data := ⟨![[(1, 1), (4, 7), (5, 4), (7, 3), (8, 0)], [(2, 8), (3, 1), (4, 0), (7, 5), (8, 3)], [(2, 5), (5, 7), (6, 3), (7, 0), (8, 1)], [(0, 6), (4, 1), (5, 8), (6, 5), (8, 4)]], ![[[48], [48, 66]], [[12], [264]], [[132]], [[17], [65], [48, 65]]]⟩
def k2 : Cache := ![(recBits% 11 0x34ae95529a5145e8b515a28f11e13c1780a614b29451ca3145a8950ea18b616b2d45a4b414d29852ca494828c5147a0f019832c648c815c2b4558a814c294340670cc1902f05d0b81642c0570aa0fc1f03d0780d81a0330620c01782e05a0881081f03a06c0d019),(recBits% 11 0x34aa94517a2d455e23c2782f014c29652aa394628b512a1d4296c2d65a8b414e29a52ca514929051ca31451e63c4780cc196328640ae1582ac550a9150298528680ce1942f05d0b61682c8560aa1001f8350680c81883005e0881082003e0700d81a),(recBits% 11 0x695d2aa5345e8b515788f05e029852ca394628b514a1d432852d85acb496829c52ca5149290518a28f41e63c0660cb194320570ad1582a4538a50d019c330650bc1742e05b0b41642c0570ac1001f03d06c0d4198320620c01782e05a0881082003e0740e01a),(recBits% 11 0xd2aa534a28bd16a2af11e13c1530a5d4b295528a3946a8b514a25442872d85a8b496829c530a594a28e5187a0f31e0330658c915c2ac550a9150298340670cc1902f05d0b81642b84007e0f81e83c06c0d41a0330640c41802e0420800f81e03a0700d81a)]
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
def z3 : ℕ × Shade := ((recBits% 11 0x1d0750aa0c2082503531211420821032053204848590620a410610c118022844085108144230440640c01482804e0680c818), 7)
def d3 : Data := ⟨![[(0, 4), (4, 8), (5, 6), (6, 5), (7, 2)], [(0, 1), (1, 6), (5, 4), (6, 3), (8, 0)], [(2, 6), (4, 1), (5, 2), (7, 5), (8, 3)], [(2, 8), (3, 6), (4, 3), (6, 4), (8, 5)]], ![[[17], [129], [66, 129]], [[33], [18, 33]], [[20], [132]], [[12], [260], [10, 260]]]⟩
def k3 : Cache := ![(recBits% 11 0x69652ba554a694518a2f45a8abc2782f014ba9652aa5146a8c516a29442862d45a4b414e298528a494728c3d0798f019832c648c815c2ac550a9150298338660c81782e85c0b41642b84007c0f41e03606a0d0198320620c0178220420800f81e03a0700d81a),(recBits% 11 0x1a574aa94d17a2b451e13c1780a614b295528a3946a8c512a214396c2d45a4b414e298528a494728c3d0798f11e032c648c815c2b4550a914c1a0338660ca1902e85c0b41642c0570ac1001f83e07a0f01b0340640c41802f05c0881082003c0700d81a),(recBits% 11 0x695d2aa5145e8b515788f09e0bc052ca554728c514a2543a862d85acb496829c534a614b294524a414728c5147a0f31e0330658c91902b8558aa150298528680ce1782e85c0b41642b8550800f81e8350680cc190310600bc1702d0440841001f03a0700d81a),(recBits% 11 0xd2ba554a28b515788f09e0bc0530a5d4aa8e51aa3145a8a512a2143a852d85a8b414e29852ca494728c5147a0f31e23c0660cb194320568ac1562a8548a814c294340670ca1782e85b0b41602b05507e0f81b0350640c41802f0440841001f03a0700d81a)]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y9.B0
