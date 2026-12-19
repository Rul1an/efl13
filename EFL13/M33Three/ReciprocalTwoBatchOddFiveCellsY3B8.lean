module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y3.B8
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [25, 112, 162, 324, 392]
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

def z8 : ℕ × Shade := ((recBits% 11 0x388b10511a2120a20c0880d01544a4148084908a1040c70c9110a21041050092122218428840a4140250490620a81482803405c0680c), 4)
def d8 : Data := ⟨![[(0, 2), (5, 3), (6, 7), (7, 6), (8, 8)], [(2, 1), (3, 6), (4, 7), (6, 2), (7, 8)], [(0, 5), (2, 0), (3, 3), (7, 1), (8, 7)], [(3, 8), (4, 1), (5, 5), (6, 6), (8, 0)]], ![[[33], [257]], [[12], [132], [12, 144]], [[132], [3, 132]], [[40], [40, 192], [40, 257]]]⟩
def k8 : Cache := ![(recBits% 11 0x1b4768ad0553aa554686d0ca1742a83d06788f05e02d45a4b414c295528a2543a862d85acb496829c534a594a292520a30cc196328640b816c2d0548a80d019c330650c81782e05b0b41001f83e07a0d81a8330640881082003e0780e01b03404c09011),(recBits% 11 0x3692d1da2b43682aa551aa143a86d0ca1742684507a0af09e0bc05a6b456829752aa2143a8650a5b0b516829c530a594a29251ca30cc1963285c0b716c2a4540a614a1a0338650bc1742d04007c0d81a8320440841001f03806c0d0130240440800f),(recBits% 11 0x6d1da2b43682a9d52aa35428650ba1542283d06788f09e02d45a2b414b294512a1d4316c2d65a4b414e29a530a594928e518660c91902e05b8b61682a0538a60d019c3305e0ba1702d85a0800fc1e0350660c8110210400780e81c03604c09010),(recBits% 11 0x368ed0da0aa754aa850da1942a83d06a0af09e0bc05a8b4d692d0530a5d4b295528a254428750ca14b616a2d2538a594a29251ca28cc1962e05a8b41522a0530a50d019c3205e0b81682003f07c0f41b0350680cc1102104007c0f01d03806c0d0130240440800f)]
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
def batch : Palette := [z8]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact ready8
end EFL13M33Three.QuadNine.OddFive.Cells.Y3.B8
