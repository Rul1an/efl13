module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddBitPass
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section


namespace EFL13M33Three.QuadNine.OddFive.Cells.Y0.B0
open Finset LL NineRows OddFour.Cells.BitPass
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [7, 88, 168, 352, 400]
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

def z0 : ℕ × Shade := ((recBits% 11 0xe42c816020940a81301602302542a8109211420814b1161212418829041862484888a112220430840a2124240320600a81201f), 2)
def d0 : Data := ⟨![[(0, 4), (3, 7), (5, 0), (7, 6), (8, 8)], [(1, 1), (2, 3), (4, 4), (6, 5), (7, 8)], [(3, 8), (4, 1), (5, 4), (6, 3), (8, 7)], [(0, 6), (1, 5), (2, 1), (4, 7), (6, 8)]], ![[[264], [192, 264]], [[18], [192], [18, 192]], [[48], [48, 65], [48, 257]], [[65], [12, 65]]]⟩
def k0 : Cache := ![(recBits% 11 0x695d28a2f45a8ad0ca1742a84507a0cf11e13c1530a594a28e516a2944a8750c560ab9552a8538a694c296528a494828e3cc788f01702d45a0ae15a2a8548a814c1a0338660ca1902f05d0b816c2d0590b01582003f07c0f01b0350680c41802f),(recBits% 11 0x1a594ae95529a514628bd14a1d4368650ba1342283d05782f014ba96528a354628b510a1d432852b0558aa14e29852ca494728c514798f11e02e05b8b61682b8568ac1562a4538a614a1a0338640bc1742c8580ac1542003e0780d81a8330620c01782e),(recBits% 11 0x34ae95529a2f4568a50da1942e85507a0d415e23c1780a5d4b295528a3946a8c516a2944a8850ea19429582ac554aa14e29852ca514728c5147a0f31702dc5a8b415a2ac550a9150298528680ce1983205e0b81682c8580ae1542003f07c0f41b0350660c41802f),(recBits% 11 0x69652ba554a694518a2f4568a50ea1b43284d08a0f419e1bc2782f014c295528a3946a8c514a254428750c55caa95429a530a514728c3c8788f01702dc5a8ae1582a8548a814e1a0328640bc1702d0590ae1582003f0780d81a8340640c41802e)]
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
def batch : Palette := [z0]
theorem checked : All roots batch := by
  intro z hz
  simp only [batch, List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact ready0
end EFL13M33Three.QuadNine.OddFive.Cells.Y0.B0
