module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y18.B4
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

def z4 : ℕ × Shade := ((recBits% 11 0xe42a4548690492921035c021242284105a0640850c8510920a410608c014428443085108188300520a21201882a04e0640c016), 0)
def d4 : Data := ⟨![[(0, 1), (1, 5), (3, 3), (7, 2), (8, 6)], [(3, 1), (4, 2), (5, 8), (6, 4), (7, 6)], [(1, 7), (2, 8), (5, 4), (6, 2), (8, 3)], [(2, 1), (5, 2), (6, 5), (7, 3), (8, 8)]], ![[[129], [40, 129]], [[40], [80], [40, 80]], [[6]], []]⟩
def k4 : Cache := ![0x13000170568000000000000000000000000000000000000000000000000000000000001f00000000000001f037400000000000000000001b000000000b00000077c000000000190000f073c00001306740067c000000,0xe0000f02de000000000000000000000000000000000000000000000000000000000001100000000000001701ee000000000000000000019000000000a0000006f60000000001c0000d073a00001c05b4007ee000000,0x1f0001c073e0000000000000000000000000000000000000000000000000000000000015000000000000015058e00000000000000000000b000000001b0000006b40000000001f0001d07be00001506ba00332000000,0x170001601e6000000000000000000000000000000000000000000000000000000000000b00000000000001a06e6000000000000000000015000000001d00000077a0000000001b0001e07be00001c07de005bc000000]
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
def z5 : ℕ × Shade := ((recBits% 11 0x721641a4503dc02234248410514128044888910214420828c21802885088910a2103005308c114220310540a4140260480640c016), 0)
def d5 : Data := ⟨![[(2, 1), (5, 4), (6, 8), (7, 3), (8, 2)], [(2, 6), (3, 3), (4, 4), (7, 7), (8, 1)], [(0, 6), (1, 1), (4, 2), (5, 8), (8, 7)], [(0, 1), (1, 6), (5, 7), (7, 2), (8, 3)]], ![[], [[24], [24, 68], [24, 132]], [[17], [34], [17, 34]], [[33], [34], [33, 130]]]⟩
def k5 : Cache := ![0x1300016056e000000000000000000000000000000000000000000000000000000000001300000000000001a06d600000000000000000001d000000001d00000036a0000000001e0001a07fe00000e07fe005b8000000,0x150001604ee000000000000000000000000000000000000000000000000000000000001900000000000001607fe00000000000000000001b000000001c0000007fa000000000090001a06e600001c057a00734000000,0x170001f077c000000000000000000000000000000000000000000000000000000000001b00000000000000f0774000000000000000000013000000001600000046c0000000001900013065400001b037c0077c000000,0x1700017056c000000000000000000000000000000000000000000000000000000000000f00000000000001b076c00000000000000000001b00000000190000004540000000001e0001f0774000017067c0037c000000]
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
def batch : Palette := [z4, z5]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ready4
  · exact ready5
end EFL13M33Three.QuadNine.OddFive.Cells.Y18.B4
