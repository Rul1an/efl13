module
public import EFL13.Outer8.Projection
public import EFL13.Outer8.Low
@[expose] public section
namespace EFLOuter8
open Finset
theorem geometric {F : Finset LL.Line} {L : LL.Line} (g : LL.Space F) (five : L.card = 5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 4) (lo : (EFL13Rank5.H67 F L).card ≤ 1) :
    ∃ (j : Pt ↪ LL.P), (∀ x, j x ∉ L) ∧ ∃ (p : Equiv.Perm Pt), ∃ n ∈ lowSpaces,
      move p (projected j F) = sys n.2 := by
  obtain ⟨j,out⟩ := outer_labels five
  refine ⟨j,out,low_complete (projected j F) (projected_space g cap j out) ?_⟩
  have cmp := card_le_card (projected_high (F := F) j out)
  rw [card_map] at cmp
  exact cmp.trans lo
end EFLOuter8
