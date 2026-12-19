module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y15.B12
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

def z12 : ℕ × Shade := ((recBits% 11 0x700541a8128a0d41880ec8509211412821032054086008910620824848890116218428620c014c2504908c0c41802a0520a00a80c), 3)
def d12 : Data := ⟨![[(3, 8), (5, 2), (6, 6), (7, 4), (8, 7)], [(1, 4), (4, 7), (6, 8), (7, 5), (8, 0)], [(1, 2), (2, 0), (4, 1), (5, 5), (8, 6)], [(2, 1), (3, 6), (4, 2), (6, 7), (7, 8)]], ![[], [[66], [24, 66], [66, 129]], [[18], [18, 36]], [[20], [132], [10, 20]]]⟩
def k12 : Cache := ![(recBits% 11 0x3e0bc0f80a1141e8329852aa514728c516a2943a8650a790f19e02b0554aa14e29a52ca5149290518a28b716c2d0570ad1582a4540a50f81ec3d0790d019c330650bc1742d85a0b215c2b0550800fc1f03d06a0d0198310600bc1701d03806c0c8130240440800f),(recBits% 11 0xf82f03e0284506a0aa614b295528a394628b512a1d429e43c6784f01582ae554a694b292518a28b816e2d85a0ae15a2ac548a814e2985287c0f41e0340670c81782e85c0b21602b84007e0f81e83c06c0d41a03005e0b81681d03806c0d01902604808810),(recBits% 11 0x1f07e07c0508a0f41a82a9752ca514728d518a2d44a8850ea19429e43c2780ac1572ac550a714d298524a394628a2e05b0b415c2b0558a714c2943e0790f01a0338640ba16c2c8580ac1542003f07c0f01b0350680cc1883005e0b40e81c03604c09010),(recBits% 11 0x7c1f82f0342283d06a0aa5d4b28d518a2d4528750ca14f21e23c2560ab15529c530a594a29251ca31451702d85a8ad1582ac550a915029c5287c0f61e0338650bc1742d0590b01582a84007e0f81b0340640c41802f05a0740e01a02604808810)]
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
def batch : Palette := [z12]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact ready12
end EFL13M33Three.QuadNine.OddFive.Cells.Y15.B12
