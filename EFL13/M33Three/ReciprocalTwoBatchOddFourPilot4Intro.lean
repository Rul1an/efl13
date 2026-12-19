module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells.Pilot4
open Finset LL NineRows OddThree.OrbitRows

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def roots : Rep := [88, 168, 352, 400]
def fastBase (r : Rep) : Bool :=
  r.all fun m => decide (m < 8192 ∧ (EFLMask.decode 13 m).card = 3)
theorem listedFast {r : Rep} (test : fastBase r = true) :
    Stripe3.Listed (base r) r ∧ ∀ M ∈ base r, M.card = 3 := by
  have data (m : ℕ) (u : m ∈ r) : m < 8192 ∧ (EFLMask.decode 13 m).card = 3 :=
    of_decide_eq_true (List.all_eq_true.mp test m u)
  constructor
  · unfold Stripe3.Listed
    ext x
    rw [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨L,hl,rfl⟩
      obtain ⟨m,u,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
      have eq : EFLOuter.mask (EFLMask.decode 13 m) = m := EFLMask.mask_decode (n:=13) (data m u).1
      rw [eq]
      exact u
    intro u
    exact ⟨EFLMask.decode 13 x,List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,u,rfl⟩),
      EFLMask.mask_decode (n:=13) (data x u).1⟩
  intro L hl
  obtain ⟨m,u,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  exact (data m u).2

theorem okBase : fastBase roots = true := by decide +kernel
theorem lab : Stripe3.Listed (base roots) roots := (listedFast okBase).1
theorem tri : ∀ M ∈ base roots, M.card = 3 := (listedFast okBase).2

def z0 : ℕ × Shade := ((recBits% 11 0x720582b030861041181502604406808a8950aa04248410520540858c8910820a30845088108144280490600980d01902c0540a00f), 1)
def d0_0 : Data := ⟨![[(7, 2), (8, 8), (3, 6), (4, 5), (5, 3)], [(4, 7), (7, 8), (8, 4), (6, 3), (5, 2)], [(3, 5), (4, 6), (6, 7), (8, 0), (2, 8)], [(5, 8), (3, 2), (7, 6), (6, 5), (1, 3)]], ![[[264], [18, 264], [132, 264]], [[48], [48, 129], [48, 192]], [], [[34]]]⟩
def partScan (w : ℕ) (u : Shade) (D : Data) (n : ℕ) (xs : Layer) : Bool :=
  xs.all fun t => (t.all fun m => decide (m < 8192)) &&
    (blocked w u t || decide (∀ j : Fin 4, pass w n t (D.tray j) = true ∨ t ∈ D.bad j))

theorem mergePart {w : ℕ} {u : Shade} {D : Data} {n : ℕ} {xs : Layer} {k : ℕ}
    (h : partScan w u D n (xs.take k) = true)
    (g : partScan w u D n (xs.drop k) = true) : partScan w u D n xs = true := by
  unfold partScan at *
  rw [← List.take_append_drop k xs, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,g⟩

end EFL13M33Three.QuadNine.OddFour.Cells.Pilot4
