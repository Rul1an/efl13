module
public import EFL13.M30Mixed.Placement
public import EFL13.M29Three.Move
@[expose] public section

namespace EFLM30Mixed
open Finset EFL13Geometry EFL13Completion EFLRestColours EFL13RankSixCatalogue EFLM29Three.Move

theorem transfer {p inv : Nat} {s dst : List Nat} (iv : invOK p inv = true)
    (test : (s.map (rename p)).toFinset = dst.toFinset) (good : Sol dst) : Sol s := by
  let σ := perm p inv iv
  have eq : permFamily σ (rawFamily s) = rawFamily dst := by
    rw [raw_move]
    ext L
    simp only [EFLM30Two.mem_raw,← List.mem_toFinset,test]
  intro Q g fixed few
  apply colorable_of_permFamily σ
  have gg := EFL13R6Brug.space_perm σ (show LL.Space Q from ⟨g.size,g.linear,g.cover⟩)
  apply good _ ⟨gg.size,gg.linear,gg.complete⟩
  · rw [EFLM31One.perm_filter σ Q (· ≠ 3),fixed,eq]
  · unfold count
    rw [EFLM31One.perm_filter σ Q (· = 3),EFL13R6Inv.card_perm]
    exact few

theorem cons_all {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (h : P x) (t : ∀ y ∈ xs, P y) : ∀ y ∈ x::xs, P y := by
  intro y m
  rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact t y m

end EFLM30Mixed
