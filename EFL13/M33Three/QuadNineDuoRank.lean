module
public import EFL13.M33Three.QuadNineForkLocal
@[expose] public section
namespace EFL13M33Three.QuadNine.Duo
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

abbrev Index := Fin 4 × Fin 3
def board : Finset Index := {(0,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)}
def leftKey (e : Index) : ℕ :=
  if e.2 = 2 then 1 else if (e.1 = 2) = (e.2 = 0) then 2 else 0
def rightKey (e : Index) : ℕ :=
  if e.1 < 2 then 1 else if e.2 = 2 then e.1.val else 2 - leftKey e
def budget (i : Fin 4) : ℕ := if i < 2 then 2 else 3

set_option synthInstance.maxSize 3000 in
theorem rankOK : BKW.RankInj board leftKey rightKey := by
  unfold BKW.RankInj
  decide +kernel

theorem rankCap : ∀ e ∈ board,
    (board.filter (BKW.arc leftKey rightKey e)).card < budget e.1 := by
  decide +kernel

theorem paint (D : Index → Finset (Fin 13)) (ok : ∀ e ∈ board, budget e.1 ≤ (D e).card) :
    ∃ c : Index → Fin 13, (∀ e ∈ board, c e ∈ D e) ∧
      ∀ e ∈ board, ∀ f ∈ board, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f := by
  have hout (e) (m : e ∈ board) :
      (board.filter (BKW.arc leftKey rightKey e)).card < (D e).card :=
    lt_of_lt_of_le (rankCap e m) (ok e m)
  obtain ⟨c,hc,d⟩ := BKW.kernel_colouring (BKW.arc leftKey rightKey) board
    (fun S _ => BKW.stable_kernel leftKey rightKey S) board Subset.rfl D hout
  refine ⟨c,hc,?_⟩
  intro e m f n ne touch
  rcases touch with h|h
  · rcases lt_trichotomy (leftKey e) (leftKey f) with lt|eq|gt
    · exact d e m f n (.inl ⟨h,lt⟩)
    · exact (ne (rankOK.1 e m f n h eq)).elim
    exact (d f n e m (.inl ⟨h.symm,gt⟩)).symm
  rcases lt_trichotomy (rightKey e) (rightKey f) with lt|eq|gt
  · exact d e m f n (.inr ⟨h,lt⟩)
  · exact (ne (rankOK.2 e m f n h eq)).elim
  exact (d f n e m (.inr ⟨h.symm,gt⟩)).symm

end EFL13M33Three.QuadNine.Duo
