module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y12.B4
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [152, 224, 296, 336, 388]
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

def z4 : ℕ × Shade := ((recBits% 11 0x709610a85506a04a2811016023834c2829032052444808911121242082891120228448840a0128240460660a81482802c0540a00f), 4)
def d4 : Data := ⟨![[(3, 3), (4, 8), (6, 1), (7, 0), (8, 6)], [(2, 2), (3, 1), (4, 3), (7, 7), (8, 0)], [(4, 6), (5, 7), (6, 0), (7, 3), (8, 2)], [(1, 2), (3, 6), (5, 5), (7, 1), (8, 8)]], ![[], [[20]], [[48], [48, 257]], [[34], [258], [72, 258]]]⟩
def k4 : Cache := ![(recBits% 11 0x343685d0aa1141e8328e518a2d4528750ca14b616b2d255caa95429c534a5949290518a28f41e43c05c0b716c2d4568ac1562a8548a814c294340670c81782e85c0b41642c0570aa1001f83e06c0d41a0330620bc1702204007c0f01d03806c0d0190260480880f),(recBits% 11 0x34368650aa1141a82a8e518a2d4528950ea194296c2d65a8b41582ae558aa94e29a52ca514929051ca30f31e23c05c0b716a2b8568ac1562a8548a814e294340670bc1742d85a0b21602b0550800fc1f0360680c81802f05a0841001f03a06c0d0130240440800f),(recBits% 11 0xd0da1942e85507a0d4154728c516a2944a8750c5b0b59692d0560ab95529c52ca514828c5147a0f31702d85a0ae15a2b0548a814e294340670cc1942f05d0b816c2c8580ae1582003f07c0f41e03606a0d0190310600b81682204207c0f01d03806c0c8130240440800f),(recBits% 11 0x68650ba1141e8350551ca3145a8950ea14b616b2d0560ab9562a8538a694c296524a414728c3d0798f11e02e05b8b51682b8568a914c294340660ca1902f05d0b61642c0570ac1541f83e0780d81a8340620c01782d0440841001f03a0700d81a03204808810)]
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
def batch : Palette := [z4]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact ready4
end EFL13M33Three.QuadNine.OddFive.Cells.Y12.B4
