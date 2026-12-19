module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCells
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveHall
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFive.Cells
open Finset LL NineRows OddThree.OrbitRows
open OddTwo.Small (colour)
open OddFour.Cells (board shell check sound)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Data := OddFour.Cells.Data
abbrev Palette := OddFour.Cells.Palette

/-- One fixed full layout `[5, 5, 5, 5]`: passes `OddFour.Cells.check` and has a full fourth tray. -/
def certifyFull (r : Rep) (w : ℕ) (u : Shade) (D : Data) : Bool :=
  check r w u D && decide (5 ≤ (D.tray 3).length)

theorem wordFull {r : Rep} {w : ℕ} {u : Shade} {D : Data}
    (lab : Stripe3.Listed (base r) r) (tr : ∀ M ∈ base r, M.card = 3)
    (ok : certifyFull r w u D = true) : readyFull (base r) (colour w) u := by
  obtain ⟨hc, hlen⟩ := Bool.and_eq_true_iff.mp ok
  have h := hc
  simp only [check, shell, Bool.and_eq_true] at h
  have nd3 : (D.tray 3).Nodup := (of_decide_eq_true h.1.1.1 3).1
  have size3 : (board D 3).card = (D.tray 3).length :=
    List.toFinset_card_of_nodup nd3
  refine ⟨board D, sound lab tr hc, ?_⟩
  rw [size3]
  exact of_decide_eq_true hlen

def All (r : Rep) (L : Palette) : Prop :=
  ∀ z ∈ L, readyFull (base r) (colour z.1) z.2

theorem append {r : Rep} {a b : Palette} (ha : All r a) (hb : All r b) :
    All r (a ++ b) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (ha z) (hb z)

def CellsOK {r : Rep} (K : Slim.Kit r) : Prop :=
  ∀ z ∈ K.palette, readyFull (base r) (colour z.1) z.2

theorem cellsOK {r : Rep} {K : Slim.Kit r} {L : Palette} (eq : K.palette = L)
    (h : All r L) : CellsOK K := by
  intro z hz
  exact h z (eq ▸ hz)

end EFL13M33Three.QuadNine.OddFive.Cells
