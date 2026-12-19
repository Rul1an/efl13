module
public import EFL13.Rank5Local.ZloTak
public import EFL13.Submission79W
@[expose] public section

namespace EFL13Geometry
open Finset LL EFLA5 EFL13Rank5
def nonRest5 (Q : Family) : Prop := ∃ (L : Line) (M0 : Family), L ∈ Q ∧ L.card = 5 ∧
  (∀ M ∈ Q, M ≠ L → M.card ≤ 4) ∧ (H67 Q L).card ≤ 1 ∧ M0 ⊆ Out Q L ∧
  (∀ M ∈ M0, ∀ N ∈ M0, M ≠ N → Disjoint M N) ∧ ¬ A5 Q L M0

theorem nonRest5_color {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cov : Covers Q)
    (h : nonRest5 Q) : EFL13Completion.Colorable Q := by
  obtain ⟨L,M0,l,sz,short,hH,sub,dis,good⟩ := h
  exact EFLZlo.a4_zlo ⟨size,lin,cov⟩ l sz short hH sub dis good
end EFL13Geometry
