module
public import EFL13.M34NF.Finish
public import EFL13.M34.Profile34
@[expose] public section

namespace EFLM34NF
open Finset EFL13Geometry EFLM34Overlap EFL13RankSixCatalogue EFL13M32Pairs LL

private theorem filter_perm (p : Equiv.Perm Point) (Q : Family) (b : Nat → Prop) [DecidablePred b] :
    (permFamily p Q).filter (fun L => b L.card) = permFamily p (Q.filter (fun L => b L.card)) := by
  ext L
  constructor
  · intro l
    obtain ⟨l,h⟩ := mem_filter.mp l
    obtain ⟨M,m,rfl⟩ := mem_image.mp l
    exact mem_image.mpr ⟨M,mem_filter.mpr ⟨m,by simpa only [card_map] using h⟩,rfl⟩
  · intro l
    obtain ⟨M,m,rfl⟩ := mem_image.mp l
    obtain ⟨m,h⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_image.mpr ⟨M,m,rfl⟩,by simpa only [card_map] using h⟩

theorem single_six (norm : Normal 6 lv6) {Q : Family} (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (twelve : (P Q).card = 12) (few : (T Q).card ≤ 22)
    (a : Point) (six : (thru (P Q) a).card = 6)
    (other : ∀ x, x ≠ a → (thru (P Q) x).card ≤ 4) : EFL13Completion.Colorable Q := by
  have size (L) (l : L ∈ P Q) := (mem_filter.mp l).2
  have ev (x : Point) : (thru (P Q) x).card % 2 = 0 := by
    have d := split_degree g rk x
    change (thru (P Q) x).card + 2*(thru (T Q) x).card = 12 at d
    omega
  obtain ⟨p,plan,h,eq⟩ := plans_cover norm size twelve ev a six other
  apply colorable_of_permFamily p
  have gg := EFL13R6Brug.space_perm p (show Space Q from ⟨g.size,g.linear,g.cover⟩)
  apply plans_color ⟨gg.size,gg.linear,gg.complete⟩ _ _ plan h
  · exact (filter_perm p Q (· = 2)).trans eq
  · intro L l
    obtain ⟨M,m,rfl⟩ := mem_image.mp l
    rw [card_map]; exact rk M m
  · change ((permFamily p Q).filter (fun L => 3 ≤ L.card)).card ≤ 22
    rw [filter_perm p Q (fun n => 3 ≤ n),EFL13R6Inv.card_perm]
    exact few

end EFLM34NF
