module
public import EFL13.M34NF.Shapes
public import EFL13.M34.SpokeGeometry
@[expose] public section

namespace EFLM34NF
open Finset EFL13Geometry EFLM34Overlap EFL13RankSixCatalogue LL

def qualifies (G : Family) := decide ((thru G 12).card = 6 ∧ ∀ x : Fin 13, x ≠ 12 → (thru G x).card ≤ 4)
def witnessed (s : Shape) :=
  let G := restore (EFLM34Overlap.family s) 12
  !qualifies G || plans.any (fun p => decide (G = EFLM34Overlap.family p.rows))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem all_witnessed : lv6.all witnessed = true := by decide +kernel

theorem plans_cover (norm : Normal 6 lv6) {G : Family} (size : ∀ L ∈ G, L.card = 2)
    (twelve : G.card = 12) (even : ∀ x, (thru G x).card % 2 = 0)
    (a : Point) (da : (thru G a).card = 6) (other : ∀ x, x ≠ a → (thru G x).card ≤ 4) :
    ∃ p : Equiv.Perm Point, ∃ plan ∈ plans, permFamily p G = EFLM34Overlap.family plan.rows := by
  let s := Equiv.swap a (12 : Point)
  have sa : s a = 12 := Equiv.swap_apply_left _ _
  let G₀ := permFamily s G
  have rank (p : Equiv.Perm Point) : ∀ L ∈ permFamily p G, L.card = 2 := by
    intro L l
    obtain ⟨M,m,rfl⟩ := mem_image.mp l
    rw [card_map,size M m]
  have at₀ : (thru G₀ 12).card = 6 := by simpa only [sa] using (thru_perm s G a).trans da
  have res := residual_count G₀ 12 ((EFL13R6Inv.card_perm s G).trans twelve) at₀
  obtain ⟨src,mem,q,fix,mapped⟩ := norm _ (fun L l => ⟨rank s L (mem_filter.mp l).1,(mem_filter.mp l).2⟩) res
  let p := s.trans q
  let G₁ := permFamily p G
  have pa : p a = 12 := by change q (s a) = 12; rw [sa,fix]
  have gap : residual G₁ 12 = EFLM34Overlap.family src := by
    change residual (permFamily (s.trans q) G) 12 = _
    rw [← EFL13R6Brug.permFamily_trans,← fix,residual_perm]
    exact mapped
  have ev (x : Point) : (thru G₁ x).card % 2 = 0 := by
    obtain ⟨y,rfl⟩ := p.surjective x
    rw [thru_perm]; exact even y
  have eq : restore (EFLM34Overlap.family src) 12 = G₁ := gap ▸ restored G₁ (rank p) ev 12
  have qq : qualifies G₁ = true := by
    apply decide_eq_true
    constructor
    · simpa only [pa] using (thru_perm p G a).trans da
    · intro x ne
      obtain ⟨y,rfl⟩ := p.surjective x
      rw [thru_perm]
      exact other _ (fun ya => ne ((congrArg p ya).trans pa))
  have ok := List.all_eq_true.mp all_witnessed _ mem
  simp only [witnessed,eq,qq,Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨plan,belongs,hit⟩ := ok
  exact ⟨p,plan,belongs,hit⟩

end EFLM34NF
