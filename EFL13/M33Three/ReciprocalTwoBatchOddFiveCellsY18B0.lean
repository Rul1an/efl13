module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y18.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [224, 259, 292, 328, 400]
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

def z0 : ℕ × Shade := ((recBits% 11 0x390720522a4303dc0222424841052092845008911122042882904184304600a1114220430520a2124220330540a4140260480640c015), 5)
def d0 : Data := ⟨![[(3, 1), (4, 4), (5, 6), (6, 2), (7, 8)], [(0, 6), (1, 1), (3, 3), (5, 8), (8, 7)], [(0, 7), (1, 0), (5, 3), (7, 2), (8, 1)], [(2, 4), (4, 8), (6, 0), (7, 7), (8, 2)]], ![[[40], [136]], [[10], [10, 33]], [[129]], [[68], [18, 68]]]⟩
def k0 : Cache := ![0xc0000f02de0000000000000000000000000000000000000000000000000000000000015000000000000017056e00000000000000000001900000000120000006f20000000001c00019057800000e07bc007ee000000,0x1b0001f073c000000000000000000000000000000000000000000000000000000000001f00000000000000f0774000000000000000000007000000001300000056c0000000001b0001e077800001302740067c000000,0x17000170568000000000000000000000000000000000000000000000000000000000001f00000000000001e077400000000000000000001a00000000130000006740000000001d0001f055c00001f073c0066c000000,0x160001605e6000000000000000000000000000000000000000000000000000000000001900000000000001206b6000000000000000000015000000000f0000007fc000000000190001c037a00001c05fe0079c000000]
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
def z1 : ℕ × Shade := ((recBits% 11 0x721640a4324206c0c7068450820a4128210294228250089111214420510a1140228448860c21802884a08c1141902804e06c0b014), 2)
def d1 : Data := ⟨![[(0, 1), (1, 0), (3, 6), (6, 3), (8, 4)], [(2, 0), (3, 5), (4, 1), (7, 6), (8, 8)], [(4, 8), (5, 3), (6, 4), (7, 1), (8, 0)], [(0, 7), (5, 5), (6, 1), (7, 4), (8, 6)]], ![[[10], [65], [12, 65]], [[136]], [[48]], [[33], [33, 68]]]⟩
def k1 : Cache := ![0x1900017077c0000000000000000000000000000000000000000000000000000000000017000000000000013056800000000000000000001d000000001b00000065c000000000130001f037400000b06340077c000000,0x140001605ee000000000000000000000000000000000000000000000000000000000001b000000000000016077c00000000000000000001a000000001d0000005fe000000000190001a06e600001c065a003b8000000,0x70001505ee000000000000000000000000000000000000000000000000000000000001a00000000000001b06d600000000000000000000c000000001d0000007720000000001c0001e06bc00001b05fc007be000000,0x170001705ac000000000000000000000000000000000000000000000000000000000001a00000000000000b067400000000000000000001d000000001c0000003680000000001f0001f05dc00001706fc007f8000000]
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
def z2 : ℕ × Shade := ((recBits% 11 0xe42c8148a4840d702e0110a0a408508a0912222440851081442844588610a21030053094124240450880c4180270340640b014), 0)
def d2 : Data := ⟨![[(2, 2), (3, 7), (4, 4), (5, 5), (8, 6)], [(0, 6), (1, 1), (3, 5), (7, 8), (8, 7)], [(1, 3), (2, 4), (6, 1), (7, 7), (8, 8)], [(0, 4), (5, 2), (6, 8), (7, 6), (8, 3)]], ![[[40], [20, 40]], [[9], [129], [9, 18]], [[68], [130], [34, 68]], []]⟩
def k2 : Cache := ![0x1c0001e06fe000000000000000000000000000000000000000000000000000000000000b00000000000001c05fe00000000000000000001300000000050000005ea000000000190001a067600001c077a003ac000000,0x13000170568000000000000000000000000000000000000000000000000000000000001e00000000000000f067c00000000000000000001f000000001a00000055c0000000001900017037c00001b066400734000000,0x17000150526000000000000000000000000000000000000000000000000000000000001b00000000000001106b600000000000000000001f000000001f0000003ae0000000001b0000d05bc00001c079e0073a000000,0x150001705ac000000000000000000000000000000000000000000000000000000000001300000000000001b06f400000000000000000001d00000000150000006780000000001f0001b07dc00000f07f4005fc000000]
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
def z3 : ℕ × Shade := ((recBits% 11 0x720d22a4324a48c90704e011121142082d021412804288490820e3005188a10a21029050094124230300520a0130250480640b015), 0)
def d3 : Data := ⟨![[(1, 5), (3, 2), (4, 8), (6, 1), (8, 4)], [(0, 5), (2, 4), (6, 2), (7, 7), (8, 8)], [(0, 2), (3, 5), (4, 7), (5, 6), (8, 1)], [(1, 1), (5, 2), (6, 4), (7, 6), (8, 5)]], ![[], [[65], [65, 132], [65, 136]], [[9], [48], [9, 48]], [[34]]]⟩
def k3 : Cache := ![0xd0001f06ae000000000000000000000000000000000000000000000000000000000001300000000000001705a600000000000000000001300000000190000003be000000000190001a0696000015073a0073e000000,0x150001501ec000000000000000000000000000000000000000000000000000000000001b00000000000001904d400000000000000000001f000000000f00000077c0000000001f0001c07f800001d07ec00678000000,0x1d0001f07dc000000000000000000000000000000000000000000000000000000000001b00000000000001f06fc00000000000000000000300000000150000005ec000000000190001904f400000d0770007ac000000,0x130001705ac000000000000000000000000000000000000000000000000000000000001b00000000000001b06b600000000000000000001c000000001d00000063a0000000001f0000f05b600001e07be0072e000000]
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
end EFL13M33Three.QuadNine.OddFive.Cells.Y18.B0
